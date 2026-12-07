-- Prove2me | solution 1 for GlobalTheory.Mem.LiftBound.norm_mM_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:03.248339+00:00
-- url     : https://prove2.me/submissions/58e2135f-617e-4293-9e4d-28bfb3bb882d

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorActionUnitaryPolynomialBoundStatement
import Definitions.hex_03.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeakWeilRepEqUnitSmulOscillatorRealPointsStatement
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilRepThetaFunctionPolynomialGrowthRealPoints
import Theorems.hex_99.hex_7e.Thm_GlobalTheory_Mem_LiftBound_entry_le
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_da.hex_18.Thm_GlobalTheory_Mem_AutSpace_normInf_nonneg
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_96.hex_34.Thm_GlobalTheory_RealWeil_mM_apply
import Theorems.hex_54.hex_37.Thm_GlobalTheory_SmoothForms_normInf_nonneg
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftBound
variable {D : D7}
namespace GlobalTheory.Mem.LiftBound
theorem _root_.solution (θ : InfF D) (S T : HSp D) (a : GA D S) (b : GA D T) (p q : GlobalTheory.RealWeil.Ix S T) :
    ‖GlobalTheory.RealWeil.mM θ S T (a, b) p q‖ ≤ normInf θ S a * normInf θ T b := by
  have ha := GlobalTheory.SmoothForms.normInf_nonneg (θ := θ) a
  have hb := GlobalTheory.SmoothForms.normInf_nonneg (θ := θ) b
  rw [GlobalTheory.RealWeil.mM_apply, GlobalTheory.RealWeil.blk, blockDiagonal_apply]
  split_ifs
  · rw [kroneckerMap_apply, transpose_apply, norm_mul, mul_comm]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) ha
    · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (entry_le θ S a p.2 q.1.2 p.1.2)
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (entry_le θ T b p.2 p.1.1 q.1.1)
  · rw [norm_zero]
    exact mul_nonneg ha hb
end GlobalTheory.Mem.LiftBound
