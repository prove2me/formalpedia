-- Prove2me | solution 1 for GlobalTheory.T.regular_at_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:32:35.299693+00:00
-- url     : https://prove2.me/submissions/303c4512-665f-4c9e-a07b-1e9df1e7f5db

import Mathlib
import Definitions.hex_c2.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularAtTranslate
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_4e.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularAtTranslateStatement
import Theorems.hex_c0.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_BT_QFGroup_regularAt_translate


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (σ : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ Γ.G) (t : T), toUnit (genPt R) ≫ σ = Γ.pt t → ∀ (f : T → FractionRing R) (g : Γ.G.left), Γ.RegularAt f (((toUnit Γ.G ≫ σ) * 𝟙 Γ.G).left g) → Γ.RegularAt (fun h => f (t * h)) g := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.QFGroup.regularAt_translate | exact GlobalTheory.CompanionTheory.Ar.BT.QFGroup.regularAt_translate | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.QFGroup.regularAt_translate <;> assumption)
end _root_.GlobalTheory.T
