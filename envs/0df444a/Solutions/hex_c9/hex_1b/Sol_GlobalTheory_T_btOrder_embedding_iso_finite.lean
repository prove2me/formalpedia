-- Prove2me | solution 1 for GlobalTheory.T.btOrder_embedding_iso_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:19:52.551138+00:00
-- url     : https://prove2.me/submissions/589d5d6b-da83-4a51-85fd-d52c093800f4

import Mathlib
import Definitions.hex_9e.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEmbeddingIsoFinite
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_fb.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEmbeddingIsoFiniteStatement
import Theorems.hex_04.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_BT_FiniteIso_isIso_of_finite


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (j : Γ.G.left ⟶ Spec (CommRingCat.of (Γ.btOrder ⊤))), Γ.IsEmb (Γ.btOrder ⊤) j → IsFinite Γ.G.hom → IsIso j := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.FiniteIso.isIso_of_finite | exact GlobalTheory.CompanionTheory.Ar.BT.FiniteIso.isIso_of_finite | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.FiniteIso.isIso_of_finite <;> assumption)
end _root_.GlobalTheory.T
