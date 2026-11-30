-- Prove2me | solution 1 for GlobalTheory.DSSU.isSqIntIrrS_stdFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:59:13.927481+00:00
-- url     : https://prove2.me/submissions/a59e2c9d-d308-4cb3-a895-bb89f3b33fd1

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_0c.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLocGrowthA
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Theorems.hex_2f.hex_fe.Thm_GlobalTheory_DSSU_borelSpace_SUJ
import Theorems.hex_c1.hex_01.Thm_GlobalTheory_DSSU_mem_UJset_allPos_iff
import Theorems.hex_ba.hex_42.Thm_GlobalTheory_DSSU_compactSpace_SUJ_allPos
import Theorems.hex_f2.hex_4f.Thm_GlobalTheory_DSSU_stdRep_irred_KS
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_77.hex_b8.Thm_GlobalTheory_Dec_isSqIntIrr_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.DSSU
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [instance] Fam.nacg Fam.ips
namespace GlobalTheory.DSSU
theorem _root_.solution (lam : Fin (n + 1) → ℝ) : IsSqIntIrrS (allPos (n + 1)) ((stdFam (n + 1)).π lam) := by
  obtain ⟨h1, h2, ⟨⟨h3, h4⟩, h5, h6⟩, -, -⟩ := isSqIntIrr_std n
  refine ⟨h1, h2, ⟨⟨h3, fun a ha b hb => h4 a ha.1 b hb.1⟩, fun g hg => h5 g hg.1,
    fun v => (h6 v).mono fun g hg => hg.1⟩,
    fun S _ hS => stdRep_irred_KS S fun g hg => hS g ⟨(mem_UJset_allPos_iff g).2 hg.1, hg.2⟩, ?_⟩
  intro μ _ v w
  haveI := compactSpace_SUJ_allPos (n := n + 1)
  haveI := borelSpace_SUJ (allPos (n + 1))
  have hc : Continuous (fun g : SUJ (allPos (n + 1)) => umat g.1) :=
    (Units.continuous_val.comp continuous_subtype_val).comp continuous_subtype_val
  have hf : Continuous fun g : SUJ (allPos (n + 1)) => ⟪w, stdRep (umat g.1) v⟫_ℂ :=
    continuous_const.inner ((h6 v).comp_continuous hc fun g => g.1.2)
  exact hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
end GlobalTheory.DSSU
