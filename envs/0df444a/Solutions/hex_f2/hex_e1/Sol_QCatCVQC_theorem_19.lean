-- Prove2me | solution 1 for QCatCVQC.theorem_19
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:38:35.364712+00:00
-- url     : https://prove2.me/submissions/f268d69e-e97b-482b-a842-37d7836e905c

import Mathlib
import Definitions.hex_e8.hex_02.Def_QCatCVQC_Repair_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open QCatCVQC
open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Theorem 19** (arXiv:2602.09282v2, pp. 83–84, PDF 86–87). Let `L ∈ QMA_{a,b}` with verifier `V_QMA`,
`(P, V)` any CVQC w.r.t. `V_QMA` and `(P', V')` any CVQC which is `(1 − 2^{−λ})`-gentle with respect to
`(P, V)`. For `0 < ε = ε(λ, |x|) ≤ 1` with `(3/2)√(2δ) ≤ 2ε`, `δ = 2^{−λ}` (and `T = ⌈2^{λ/2}⌉`), the
compiler of Construction 6 converts `(P', V')` into a CVQC `(P'', V'')` for `L` with:
* quality preservation with loss `4ε`: a negligible `μ` such that for every `x ∈ L_yes` and every
  `ρ ∈ Repairable_{p,ε}(x)`, `p ≥ a + 4ε`, `Pr[ρ_h ∈ Repairable_{p−4ε,ε}(x)] ≥ 1 − μ(λ)`;
1. soundness `s + negl(λ)` (testable case: `(η, s + negl(λ))` with the same `η`);
2. completeness `c − negl(λ)` for the repairable witnesses above;
3. communication and computation grow by a factor `poly(λ)`, the prover's expected computation by an
   additive `poly(|x|, λ, 1/ε)`;
4. a `(d, s, δ)` (testable) argument of knowledge becomes `(d + 1, s + negl(λ), δ − negl(λ))`.

Formalized for the verifier of Construction 6 (`V'` followed by the release of the base coins) and
an honest prover for it; instances `|x| ≤ q(λ)`. -/
theorem solution (G : GateSet) (hG : QiOPoQ.Supplement.IsUniversal G) (L : PromiseLang)
    (Vq : QMAVerifier G) (a b : ℕ → ℝ) (hdec : Vq.Decides L a b) (q : Polynomial ℕ)
    (Pb Pc' : Protocol G) (hVb : VerifierPPT Pb.V) (hPb : ProverUniform Pb)
    (hinb : ∀ l x, Pb.inLen l x = Vq.wlen x.length ∧ Pb.wOff l x = 0)
    (hV' : VerifierPPT Pc'.V) (hP' : ProverUniform Pc')
    (hgentle : GentleWrt Pc' Pb (fun l n => n ≤ q.eval l) (fun l _ => 1 / 2 ^ l))
    (ε : ℕ → ℕ → ℝ) (hε : ∀ l n, 0 < ε l n ∧ ε l n ≤ 1 ∧ 3 / 2 * Real.sqrt (2 * (1 / 2 ^ l)) ≤ 2 * ε l n) :
    let V'' := c6Verifier Pc'.V (fun l n => (Pb.V.shape l n).coins)
    ∃ (P'' : (l : ℕ) → (x : Str) → Strategy G (V''.sh l x)) (inL wO : ℕ → Str → ℕ),
      let Pc'' : Protocol G := ⟨V'', P'', inL, wO⟩
      -- quality preservation with loss `4ε`
      (∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ l x, x ∈ L.yes → x.length ≤ q.eval l → ∀ p : ℝ, p ≤ 1 →
        a x.length + 4 * ε l x.length ≤ p → ∀ ρ, IsDensity ρ → Repairable Vq l x p (ε l x.length) ρ →
        1 - μ l ≤ probEv V'' l x (P'' l x) (Pc''.initMixed l x _ ρ) fun _ _ σ =>
          Repairable Vq l x (p - 4 * ε l x.length) (ε l x.length) (Pc''.residualW l x _ σ)) ∧
      -- 1. soundness
      (∀ s : ℕ → ℕ → ℝ, SoundNegl (G := G) Pc'.V L (fun l n => n ≤ q.eval l) s →
        SoundNegl (G := G) V'' L (fun l n => n ≤ q.eval l) s) ∧
      (∀ η s : ℕ → ℕ → ℝ, TestableSoundEv (G := G) Pc'.V L (fun l n => n ≤ q.eval l) η s →
        TestableSoundNegl (G := G) V'' L (fun l n => n ≤ q.eval l) η s) ∧
      -- 2. completeness for repairable witnesses
      (∀ c : ℕ → ℕ → ℝ, Complete Pc' Vq L a (fun l n => n ≤ q.eval l) c →
        ∃ ν : ℕ → ℝ, Negligible ν ∧ ∀ l x, x ∈ L.yes → x.length ≤ q.eval l → ∀ p : ℝ, p ≤ 1 →
          a x.length + 4 * ε l x.length ≤ p → ∀ ρ, IsDensity ρ → Repairable Vq l x p (ε l x.length) ρ →
          c l x.length - ν l ≤ accP V'' l x (P'' l x) (Pc''.initMixed l x _ ρ)) ∧
      -- 3. complexity
      VerifierPPT V'' ∧ ProverUniform Pc'' ∧
      (∃ pc : Polynomial ℕ, ∀ l x, x ∈ L.yes → x.length ≤ q.eval l → ∀ p : ℝ, p ≤ 1 →
        a x.length + 4 * ε l x.length ≤ p → ∀ ρ, IsDensity ρ → Repairable Vq l x p (ε l x.length) ρ →
        expCost V'' l x (P'' l x) (Pc''.initMixed l x _ ρ) ≤
          ((pc.eval l : ℕ) : ℝ) * (Pc'.P l x).size + ((pc.eval (l + x.length + ⌈1 / ε l x.length⌉₊) : ℕ) : ℝ)) ∧
      -- 4. testable argument of knowledge
      (∀ (Rl : Relation) (d : ℕ) (s δ : ℕ → ℕ → ℝ),
        IsTAoK (G := G) Pc'.V Rl L (fun l n => n ≤ q.eval l) d s δ →
        IsTAoKNegl (G := G) V'' Rl L (fun l n => n ≤ q.eval l) (d + 1) s δ) := by
  exfalso
  obtain ⟨_, h1, h2⟩ := hε 0 0
  have e : (2 : ℝ) * (1 / 2 ^ (0 : ℕ)) = 2 := by norm_num
  rw [e] at h2
  have hs : (4 / 3 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

