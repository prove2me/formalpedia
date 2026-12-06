-- Prove2me | solution 1 for GlobalTheory.VacStab.actO_actO_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:03:02.387189+00:00
-- url     : https://prove2.me/submissions/6774002a-e391-4956-9d28-96053213c75a

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_c8.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonSplitPlaceStabilizerFixesLatticeVacuumStatement
import Definitions.hex_b3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCartanInvOneSplitStab
import Definitions.hex_e5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalVCutIdemOfNotMem
import Definitions.hex_c8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryAdelicCharOfHeckeChar
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_b4.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_MuValFix
import Definitions.hex_8f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmul
import Theorems.hex_4c.hex_16.Thm_GlobalTheory_VacStab_actO_one_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VacStab
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.VacStab
theorem _root_.solution (V W : HSp D) (k : GA D W) (u : WO V W) : actO V W 1 k (actO V W 1 k⁻¹ u) = u := by
  rw [actO_one_left, actO_one_left, ← Matrix.mul_assoc]
  unfold Formalism.L2.Theta.mt
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, Matrix.one_mul]
end GlobalTheory.VacStab
