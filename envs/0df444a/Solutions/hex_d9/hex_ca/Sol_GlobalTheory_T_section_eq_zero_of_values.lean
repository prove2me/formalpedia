-- Prove2me | solution 1 for GlobalTheory.T.section_eq_zero_of_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:51:12.743533+00:00
-- url     : https://prove2.me/submissions/ecc0d01b-c2b8-4ffa-b18f-26c6bf6b35a2

import Mathlib
import Definitions.hex_ec.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValues
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Theorems.hex_a5.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_BT_section_eq_zero_of_val_generic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (U : Γ.G.left.Opens) (s : Γ(Γ.G.left, U)), (∀ (t : T) (h : ⊤ ≤ (Γ.pt t).left ⁻¹ᵁ U), valAt (Γ.pt t).left U h s = 0) → s = 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.section_eq_zero_of_val_generic | exact GlobalTheory.CompanionTheory.Ar.BT.section_eq_zero_of_val_generic | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.section_eq_zero_of_val_generic <;> assumption)
end _root_.GlobalTheory.T
