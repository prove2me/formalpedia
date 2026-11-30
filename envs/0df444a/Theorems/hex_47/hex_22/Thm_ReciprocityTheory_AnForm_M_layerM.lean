-- Prove2me | Theorems.hex_47.hex_22.Thm_ReciprocityTheory_AnForm_M_layerM
-- name    : ReciprocityTheory.AnForm.M.layerM
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:36:11.146224+00:00
-- url     : https://prove2.me/theorems/472255fb-0efb-5bb8-b5dd-fc974dc512b8
-- title:
--   M: layer M
-- statement:
--   The M construction uses the layer M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/ProjectiveLineFubiniStudyFacts.lean#L25-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/ProjectiveLineFubiniStudyFacts.lean#L25-L107

import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_1d.hex_92.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShift
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurve
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_64.hex_a8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PushLocalStatement
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_f1.hex_f5.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Measure
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_7d.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLinePartitionContinuousCoe
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M

theorem ReciprocityTheory.AnForm.M.layerM :
    IsPotentialAddStatement ∧
    IsPotentialZsmulStatement ∧
    IsPotentialRsmulStatement ∧
    IsPotentialPullbackStatement ∧
    IsPshAddStatement ∧
    IsPshRsmulStatement ∧
    PshShiftStatement ∧
    RegularAtlasStatement ∧
    SNCInducedAtlasStatement ∧
    ExistsPartitionStatement ∧
    LocDensBaseStatement ∧
    LocDensContStatement ∧
    LocDensChartStatement ∧
    IntegralWithIndepStatement ∧
    MIntEqStatement ∧
    MIntAtlasIndepStatement ∧
    MIntegrableContStatement ∧
    MIntSymmStatement ∧
    MIntAddStatement ∧
    MIntZsmulStatement ∧
    MIntRsmulStatement ∧
    MIntLinearStatement ∧
    MIntNonnegStatement ∧
    MIntMeasureStatement ∧
    MaMeasureStatement ∧
    MaMeasureMonoStatement ∧
    LocDensPosStatement ∧
    AnalyticNullStatement ∧
    MIntCongrNullStatement ∧
    StokesStatement ∧
    ByPartsSymmStatement ∧
    ByPartsNonposStatement ∧
    MassIndepStatement ∧
    LogNormIntegrableStatement ∧
    PoincareLelongCurveStatement ∧
    PoincareLelongStatement ∧
    PushForwardStatement ∧
    LocDensPullbackStatement ∧
    RankDropStatement ∧
    DegreeFormulaStatement ∧
    DegreeFormulaIntStatement := by sorry
