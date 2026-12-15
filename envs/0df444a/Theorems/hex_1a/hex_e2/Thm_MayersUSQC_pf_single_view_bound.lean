-- Prove2me | Theorems.hex_1a.hex_e2.Thm_MayersUSQC_pf_single_view_bound
-- name    : MayersUSQC.pf_single_view_bound
-- status  : Disproved
-- author  : @amenyxia
-- created : 2026-12-15T14:53:29.268419+00:00
-- url     : https://prove2.me/theorems/1ae2a639-e592-5375-883f-a19c6c92cb78
-- title:
--   Mayers L2: single-view bound (Lemma 6 Eq.27)
-- statement:
--   Mayers L2: single-view bound (Lemma 6 Eq.27)
-- source:
--   orchestrator inline-publish

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling

-- inlined local definitions (platform Def modules are empty shells)
/-- I(F) = ∫ F^2 over R^k. -/
noncomputable def integralI {k : ℕ} (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ t : Fin k → ℝ, (F t) ^ 2

/-- The dilated simplex c·R_k. -/
def simplex (c : ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ c}

/-- J_{i,1-ε}(F): integrate F in coordinate i, square, integrate over
    the (1-ε)-dilated simplex in the remaining coordinates. -/
noncomputable def integralJ {k : ℕ} (ε : ℝ) (i : Fin k) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ t : Fin k → ℝ,
    if (∀ j : Fin k, j ≠ i → 0 ≤ t j) ∧ (∑ j ∈ Finset.univ.erase i, t j) ≤ 1 - ε then
      (∫ s : ℝ, F (Function.update t i s)) ^ 2 else 0

/-- M_{k,ε}: the supremum of Σ_i J_{i,1-ε}(F) / I(F) over nonzero
    square-integrable F supported on (1+ε)·R_k. -/
noncomputable def M (k : ℕ) (ε : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ F : (Fin k → ℝ) → ℝ,
    (∀ t, t ∉ simplex (1 + ε) k → F t = 0) ∧ integralI F ≠ 0 ∧
    r = (∑ i : Fin k, integralJ ε i F) / integralI F}


set_option maxHeartbeats 2000000

/-!
# L2: single-view bound `pf_single_view_bound` (Mayers quant-ph/9802025 Lemma 6, Eq.(27))

Goal: Re Tr(A.M v * Q_v * rhoCQMod v * Q_v) ≤ probView v * C, where
  Q_v = piZero v.1.1.toPub.keySet v.1.1.bt v.1.1.h (dPlus P P.ε v.1.1.toPub),
  C   = 2^{-3N} * Σ_{bt,x,z,h} expectation(bb84 x bt)(A.Mh bt h).re * B(D,e)
        (B(D,e) = labelling-probability sum over good labellings).

Proof plan (basis-expansion route; fall back to norm bound if needed):
  (i)   Q_v is a projector onto strings consistent with the public view
        (piZero / dPlus structure); rhoCQMod v carries the view weight probView v.
  (ii)  Expand Tr(M Q ρ Q) as a sum over fictive-basis strings (bt,x,z,h);
        the Q_v-support restricts the sum to a SUBSET of all strings.
  (iii) Drop the restriction (summands nonneg after .re, else bound by |·|):
        the full uniform sum is exactly 2^{3N} * C * (view weight).
  (iv)  2^{-3N} is the uniform normalization over (bt,x,z,h).
-/

namespace MayersUSQC

open Classical Matrix in

theorem pf_single_view_bound (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (hε : 0 < P.ε) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (v : ModView N rule J) :
    (trace (A.M v.1 v.2 *
        piZero v.1.1.toPub.keySet v.1.1.bt v.1.1.h (dPlus P P.ε v.1.1.toPub) *
        rhoCQMod P rule v *
        piZero v.1.1.toPub.keySet v.1.1.bt v.1.1.h (dPlus P P.ε v.1.1.toPub))).re ≤
    probView (modLaw P rule A) v *
      ((2 : ℝ) ^ (3*N))⁻¹ * (∑ bt : Fin N → Bool, ∑ x : Fin N → ZMod 2,
        ∑ z : Fin N → Bool, ∑ h : Outcome N,
          let D := (detectedSet h).filter (fun i => z i = true)
          let e : D → ZMod 2 := fun i => x i.1 - (h i.1).getD 0
          (expectation (bb84 x bt) (A.Mh bt h)).re *
            (if P.nOmin ≤ Fintype.card D then
              ∑ ℓ : D → Label,
                if (labelErrors e ℓ .inT : ℝ) < P.δ * P.pT * Fintype.card D ∧
                   ¬ ((labelErrors e ℓ .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * Fintype.card D)
                then labellingProb P.pT (1-P.pT) ℓ else 0
             else 0)) := by sorry
