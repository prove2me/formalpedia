-- Prove2me | solution 1 for GlobalTheory.Harm.pushLetters_mem_symO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:58:22.077502+00:00
-- url     : https://prove2.me/submissions/1b3fd39e-d9f9-447e-bfd1-6cd654fa3516

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_d6.hex_69.Thm_GlobalTheory_Harm_symO_mono
import Theorems.hex_4f.hex_99.Thm_GlobalTheory_Harm_map_pushLetters_symO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix NumberField
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open GlobalTheory GlobalTheory.Harm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {K : Type*} [Field K]
  {T : Type*} {p q n : ℕ}
variable (τ : T → E →+* K) {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ}
  {Λ Λ' : Submodule (𝓞 E) (Fin n → E)} {P : Poly K T p q (Fin n)}
namespace GlobalTheory.Harm
theorem _root_.solution {A : Matrix (Fin n) (Fin n) E} (h : ∀ v ∈ Λ, A *ᵥ v ∈ Λ')
    (hP : P ∈ symO p q τ Λ) : pushLetters p q τ A P ∈ symO p q τ Λ' := by
  refine symO_mono τ (Λ := Λ.map (A.mulVecLin.restrictScalars (𝓞 E))) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩; exact h v hv
  · rw [← map_pushLetters_symO]; exact ⟨P, hP, rfl⟩
end GlobalTheory.Harm
