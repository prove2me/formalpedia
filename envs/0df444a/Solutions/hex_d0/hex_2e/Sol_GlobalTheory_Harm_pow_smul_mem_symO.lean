-- Prove2me | solution 1 for GlobalTheory.Harm.pow_smul_mem_symO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:12:16.871108+00:00
-- url     : https://prove2.me/submissions/2c86ca3c-602a-4b31-9f70-16e745d5f943

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_f5.hex_52.Thm_GlobalTheory_Harm_pushLetters_mem_symO
import Theorems.hex_ad.hex_ec.Thm_GlobalTheory_Harm_pushLetters_intCast_of_isHomogeneous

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
theorem _root_.solution {M : ℤ} (h : ∀ v ∈ Λ, M • v ∈ Λ') {d : ℕ} (hd : P.IsHomogeneous d)
    (hP : P ∈ symO p q τ Λ) : (M : 𝓞 K) ^ d • P ∈ symO p q τ Λ' := by
  rw [← pushLetters_intCast_of_isHomogeneous τ M hd]
  refine pushLetters_mem_symO τ (fun v hv => ?_) hP
  rw [smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]; exact h v hv
end GlobalTheory.Harm
