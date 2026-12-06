-- Prove2me | solution 2 for GroundTheory.Global.IdeleClassLimit.le_fixedSubfield_sup_maxCyclotomic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:39:45.94605+00:00
-- url     : https://prove2.me/submissions/c78d2dce-da17-4060-a3df-871c3beb7fa2

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_b4.hex_58.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
import Theorems.hex_0f.hex_2d.Thm_GroundTheory_Global_IdeleClassLimit_exists_eq_add_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IntermediateField
  GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract ComplexConjugate NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable {K E : FiniteSubfield} [Fact (K ≤ E)] (τ : E.1 ≃ₐ[K.1] E.1)
variable {τ} (hτ : τ * τ = 1) {i : E.1} (hi : i * i = -1) (hτi : τ i = -i)
include hτ hi hτi
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution :
    E.1 ≤ (fixedSubfield τ).1 ⊔ Cyclotomic.maxCyclotomic := by
  intro x hx
  obtain ⟨s, t, hst⟩ := exists_eq_add_mul hτ hi hτi ⟨x, hx⟩
  have hx' : x = (s : ℚ̄) + (i : ℚ̄) * (t : ℚ̄) := congrArg Subtype.val hst.symm
  have hI : (i : ℚ̄) ∈ Cyclotomic.maxCyclotomic := by
    refine subset_adjoin ℚ _ ⟨4, by norm_num, ?_⟩
    have h : (i : ℚ̄) * (i : ℚ̄) = -1 := congrArg Subtype.val hi
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq (i : ℚ̄), h]
    norm_num
  rw [hx']
  exact add_mem (le_sup_left (a := (fixedSubfield τ).1) s.2)
    (mul_mem (le_sup_right (a := (fixedSubfield τ).1) hI) (le_sup_left (a := (fixedSubfield τ).1) t.2))
end GroundTheory.Global.IdeleClassLimit
