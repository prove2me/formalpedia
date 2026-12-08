-- Prove2me | Theorems.hex_15.hex_e5.Thm_GaussConstCopies_lemma_6_6
-- name    : GaussConstCopies.lemma_6_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:42.725823+00:00
-- url     : https://prove2.me/theorems/15e5cfea-5392-51f7-b5a6-a1acf8219cbd
-- title:
--   Lemma 6.6 — $S=\tfrac13(Q_{12}+Q_{13}+Q_{23})$ has $\mathrm{spec}(S)\subseteq[0,\tfrac12]\cup\{1\}$
-- statement:
--   For any number of bosonic modes $m$, let $Q=U_{\pi/4}(I\otimes|0\rangle\langle0|)U_{\pi/4}^\dagger$ be the coherent-state test. Let $S=\tfrac13(Q_{12}+Q_{13}+Q_{23})$ on the whole three-copy space $H_m^{\otimes3}$, not only its symmetric subspace. Then
--   $$\mathrm{spec}(S)\subseteq[0,\tfrac12]\cup\{1\}.$$
--
--   Differences from the source:
--   - encoding: bosonic H_m = L²(ℝ^m) ≅ F_∨(ℂ^m) → Fock model ℓ²(ℕ^m), ladder operators acting on coefficient functions; reason: the Hermite-basis unitary of p. 12; nothing is truncated
--   - encoding: U_{π/4} of Eq. (6.1), (U_θΨ)(x, y) = Ψ(cos θ x + sin θ y, −sin θ x + cos θ y) → IsRot m (π/4) U: U(|α⟩⊗|β⟩) = |cos θ α − sin θ β⟩ ⊗ |sin θ α + cos θ β⟩ for all coherent α, β ∈ ℂ^m; reason: substituting the coherent wave functions into Eq. (6.1) gives this identity; coherent product states are total, so it determines U
--   - encoding: U^{⊗2}, P_{0,24} (P₀ on copies 2 and 4) and I ⊗ |0⟩⟨0| → the fields of BosonTests m, each characterized by its action on elementary tensors; reason: each identity determines the bounded operator uniquely, and the Hilbert-space tensor-product operator satisfies it
--   - encoding: P_ab acts as P on copies a, b and as the identity on the third → ThreeCopyLift P: operators with P_ab(u_ab ⊗ v_c) = (P u)_ab ⊗ v_c for all u ∈ H⊗H, v ∈ H; reason: elementary tensors are total, so these identities determine each bounded P_ab, and P ⊗ I (relabelled) satisfies them
--   - encoding: spec(S) ⊆ [0, 1/2] ∪ {1} → spectrum ℂ S ⊆ ofReal''[0, 1/2] ∪ {1} (gapSet); reason: the complex spectrum of the bounded operator; S is self-adjoint, so this is the same condition
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Lemma 6.6, p. 16

import Definitions.hex_23.hex_f5.Def_GaussConstCopies_Boson
import Definitions.hex_9f.hex_da.Def_GaussConstCopies_TwoCopyTest

namespace GaussConstCopies

/-- **Lemma 6.6** (arXiv:2610.06794v2, Lemma 6.6, p. 16). For any number of bosonic modes `m`,
the three-copy operator `S = (Q₁₂ + Q₁₃ + Q₂₃)/3` on `H_m^{⊗3}` built from the coherent-state test
`Q = U_{π/4} (I ⊗ |0⟩⟨0|) U_{π/4}†` satisfies `spec(S) ⊆ [0, 1/2] ∪ {1}`. -/
theorem lemma_6_6 (m : ℕ) (D : BosonTests m) (L : ThreeCopyLift (QCoh D)) :
    spectrum ℂ (Sop L) ⊆ gapSet (1 / 2) := by sorry

end GaussConstCopies
