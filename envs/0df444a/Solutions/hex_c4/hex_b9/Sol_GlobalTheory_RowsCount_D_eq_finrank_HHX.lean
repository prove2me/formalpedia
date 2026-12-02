-- Prove2me | solution 1 for GlobalTheory.RowsCount.D_eq_finrank_HHX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:09:49.97646+00:00
-- url     : https://prove2.me/submissions/e93dbda7-7800-4331-9966-c5403d42d6d6

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij
import Definitions.hex_51.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsProj
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Definitions.hex_80.hex_03.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhSchurConv
import Definitions.hex_c5.hex_d5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhConvProj
import Definitions.hex_6c.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhProdConv
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_94.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFdegFdegOfLowest
import Definitions.hex_b0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrablePhLocOfIntegrablePh
import Definitions.hex_88.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DEqFinrankHHX
import Theorems.hex_08.hex_5a.Thm_GlobalTheory_RowsCount_projRowsR
import Theorems.hex_e0.hex_fb.Thm_GlobalTheory_RowsCount_unimodGf
import Theorems.hex_62.hex_0f.Thm_Formalism_L2_SG_Pf_rows_bijective
import Theorems.hex_01.hex_dd.Thm_Formalism_L2_SG_RowsDef_RowsAut_D_eq_finrank_HH
import Theorems.hex_4d.hex_52.Thm_GlobalTheory_LowestVectorDegree_isFdeg_fdegOf_lowest
import Theorems.hex_6f.hex_32.Thm_GlobalTheory_ProdFactor_integrable_phLoc_of_integrable_ph


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory GlobalTheory.RowsCount
namespace GlobalTheory.RowsCount
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D),
    Integrable X.ph (Formalism.L2.SG.ProjRows.muInf X.B.I) → X.B.D = Module.finrank ℂ (HHX X) := by
  intro D X h
  exact (Formalism.L2.SG.RowsDef.RowsAut.D_eq_finrank_HH (Formalism.L2.SG.Pf.rows_bijective projRowsR unimodGf) X.B _
    (fun v => (X.ds v).2.2.1) (fun v => (X.ds v).2.2.2.1)
    (GlobalTheory.LowestVectorDegree.isFdeg_fdegOf_lowest D X) (fun v => (X.low v).1)
    (GlobalTheory.ProdFactor.integrable_phLoc_of_integrable_ph D X h) X.Rph X.Rph_spec).1
end GlobalTheory.RowsCount
