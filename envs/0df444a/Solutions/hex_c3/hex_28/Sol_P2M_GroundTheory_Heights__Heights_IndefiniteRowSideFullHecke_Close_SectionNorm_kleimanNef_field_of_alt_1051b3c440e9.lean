-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_kleimanNef_field_of_alt_1051b3c440e9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T22:59:49.714157+00:00
-- url     : https://prove2.me/submissions/e5bea040-d699-4396-873f-9532ecfac395

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_42.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FiniteTwistsDegreeFormOfFirst
import Theorems.hex_21.hex_59.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_evalCone_liftOld_6c9ccf548a2b
import Theorems.hex_87.hex_09.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_evalCone_newCoord_mul_10dc4e7ccd2b
import Theorems.hex_7c.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_extIdeal_d0d09329c31f
import Theorems.hex_ae.hex_10.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_extPoints_eq_17e27f278a8b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm
theorem _root_.solution (h : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm.Statement) :
    GroundTheory.Heights₂.Heights.SectionNorm.Statement := by
  intro ι _ _ n P D N hN d g hg r G δ hG c j hnot w hw hz
  have hext : (AddBlockData.ofObjects D).ext = D.extIdeal := AddBlockEq.addBlockEquiv_extIdeal D
  have hpts : D.extPoints = conePoints (AddBlockData.ofObjects D).ext ℂ := AddBlockEq.extPoints_eq D
  have h1 := (h ι n P (AddBlockData.ofObjects D) (ChartForms.ofFormSystem hg)
    (GenSystem.ofIsHomogGenerators hG) N hN).2 c j (by rw [hext]; exact hnot) w
    (by rw [← hpts]; exact hw) hz
  rw [evalCone_newCoord_mul, evalCone_liftOld, norm_mul, div_div]
  exact h1
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm
