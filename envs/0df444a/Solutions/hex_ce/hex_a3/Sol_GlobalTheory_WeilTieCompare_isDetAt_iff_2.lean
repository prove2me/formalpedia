-- Prove2me | solution 2 for GlobalTheory.WeilTieCompare.isDetAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:39:46.415742+00:00
-- url     : https://prove2.me/submissions/a12dbee5-63a2-4a6d-b8c5-e3b49749eb9e

import Mathlib
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_21.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OmegaUpDownForms
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_05.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSplitIdemIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution {e : AE D} (he : IsIdempotentElem e) (V : HSp D) (g : GA D V) (x : (AE D)ˣ) :
    IsDetAt e V g x ↔ x = HeisenbergWeilMatrices.atIdem he (HeisenbergWeilMatrices.detA V g) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold IsDetAt; try unfold HeisenbergWeilMatrices.atIdem; try unfold HeisenbergWeilMatrices.detA; first | tauto | simp_all | grind | aesop)
