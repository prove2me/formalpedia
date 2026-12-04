-- Prove2me | solution 1 for UpperTheory.V.Af.Fin.emb_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:46:45.738673+00:00
-- url     : https://prove2.me/submissions/2196499f-7970-4dcc-b545-0580aa746a15

import Definitions.hex_ba.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_FormsFiniteAlt
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Theorems.hex_43.hex_ba.Thm_UpperTheory_V_Af_Fin_matrixExtendByZero_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Fin
attribute [local instance 100] LieRing.ofAssociativeRing
variable {a n : ℕ} (e : Fin a ↪ Fin n) (R : Type) [CommRing R]
variable {R}
namespace UpperTheory.V.Af.Fin
theorem _root_.solution {S : Type} [CommRing S] (f : R →+* S) (g : GL (Fin a) R) :
    Matrix.GeneralLinearGroup.map f (emb e g) = emb e (Matrix.GeneralLinearGroup.map f g) := by
  refine Units.ext ?_
  change (1 + ext0 e (g.val - 1)).map f = 1 + ext0 e (g.val.map f - 1)
  rw [Matrix.map_add _ (map_add f), matrixExtendByZero_map, Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f),
    Matrix.map_one _ (map_zero f) (map_one f)]
end UpperTheory.V.Af.Fin
