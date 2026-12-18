-- Prove2me | Theorems.hex_44.hex_4b.Thm_SwapSchur_lemma_9
-- name    : SwapSchur.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:49.047532+00:00
-- url     : https://prove2.me/theorems/444b870e-40d9-5aac-9ae7-c41c08296ebf
-- title:
--   Lemma 9: after a symmetric outcome on qudits 0,1 in the (2,1^{k−1}) sector, qudits 1,…,k are antisymmetric with probability (k+1)/(2k)
-- statement:
--   On $k+1$ qudits ($k\ge1$), with $v_0=|0\rangle\otimes|\Lambda\rangle$:
--
--   1. for every normalized $|\omega\rangle\propto\tfrac{I+P_{(0,1)}}2v_0$, $\mathrm{Tr}(\Pi^-_{1,\dots,k}|\omega\rangle\langle\omega|)=\frac{k+1}{2k}$;
--   2. for every state $\rho$ of the $(2,1^{k-1})$ isotypic component in which qudits $0,1$ are symmetric, $\mathrm{Tr}(\Pi^-_{1,\dots,k}\rho)=\frac{k+1}{2k}\mathrm{Tr}\,\rho$.
--
--   Differences from the source:
--   - reading: "(k + 1)/2k" → (k + 1)/(2k); reason: the proof (F32)-(F34) gives (k + 1)/(2k)
--   - reading: "an arbitrary state in the (2, 1^{k−1}) isotypic component conditioned on qudits 0 and 1 being symmetric" → every PSD ρ with Π_λρΠ_λ = ρ and ((I + P_(0,1))/2)ρ = ρ, with the probability written Tr(Π⁻ρ) = ((k + 1)/(2k)) Tr ρ; reason: the conditional state is the projected state; the identity is homogeneous
--   - encoding: λ = (2, 1^{k−1}) on k + 1 qudits, d ≥ k → a partition lam ⊢ k + 1 with at most d rows whose row lengths are 2 :: replicate (k − 1) 1, and k ≥ 1; reason: Lean convention; such a partition exists exactly when d ≥ k and is unique, so d ≥ k needs no separate hypothesis
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Lemma 9, p. 44

import Mathlib
import Definitions.hex_e2.hex_86.Def_SwapSchur_Basic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace SwapSchur

open QAlgorithms.Schur

/-- **Lemma 9**, arXiv:2610.02103v1, pp. 44-45. On `k + 1` qudits (`k ≥ 1`; `d ≥ k` follows from `λ` having `k` rows and at most `d`), with
`v₀ = |0⟩ ⊗ |Λ⟩`:
(i) for every normalized `|ω⟩ ∝ ((I + P_{(0,1)})/2) v₀`, `Tr(Π⁻_{1,…,k} |ω⟩⟨ω|) = (k + 1)/(2k)`;
(ii) the same holds for every state of the `(2, 1^{k−1})` isotypic component in which qudits `0, 1`
are symmetric: `Tr(Π⁻_{1,…,k} ρ) = ((k + 1)/(2k)) Tr ρ`. -/
theorem lemma_9 {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
    (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1) :
    let v0 : Vec (k + 1) d := fun x => if (x 0 : ℕ) = 0 then wedgeVec k d (fun i => x i.succ) else 0
    let r0 : Fin (k + 1) := 0
    let r1 : Fin (k + 1) := ⟨1, by omega⟩
    let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i => 1 ≤ i.val
    (∀ ω : Vec (k + 1) d, (∃ c : ℂ, ω = c • (symPair d r0 r1 *ᵥ v0)) →
      ∑ x, Complex.normSq (ω x) = 1 →
      (antisymOn d S * proj ω).trace.re = ((k : ℝ) + 1) / (2 * k)) ∧
    (∀ ρ : Op (k + 1) d, ρ.PosSemidef → isotypicProjector lam * ρ * isotypicProjector lam = ρ →
      symPair d r0 r1 * ρ = ρ →
      (antisymOn d S * ρ).trace.re = (((k : ℝ) + 1) / (2 * k)) * ρ.trace.re) := by sorry

end SwapSchur
