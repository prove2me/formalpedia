-- Prove2me | Theorems.hex_03.hex_d1.Thm_P2M_GlobalTheory_RefDatumLev_frMapAdj_nsmul__b1d56828cade
-- name    : P2M_GlobalTheory_RefDatumLev_frMapAdj_nsmul__b1d56828cade
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:55:52.205604+00:00
-- url     : https://prove2.me/theorems/03d1f40f-99ca-5620-8386-c08600c60103
-- title:
--   P2 M Global Theory Ref Datum Lev fr Map Adj nsmul  b1d56828cade: P2 M Global Theory Ref Datum Lev fr Map Adj nsmul  b1d56828cade
-- statement:
--   The P2 M Global Theory Ref Datum Lev fr Map Adj nsmul  b1d56828cade construction uses the P2 M Global Theory Ref Datum Lev fr Map Adj nsmul  b1d56828cade property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLevelDatumReferenceTupleSmallField.lean#L64-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLevelDatumReferenceTupleSmallField.lean#L64-L72

import Mathlib
import Definitions.hex_39.hex_02.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRatScalarMulIff
import Definitions.hex_df.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsScaleOfChar
import Definitions.hex_ae.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjFunBaseRoot
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodCoverGalois
import Definitions.hex_46.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjugateFormsThetaLiftEqThetaSeriesStatement
import Definitions.hex_d3.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HolomorphicSectionsSpanRestrictionStatement
import Definitions.hex_87.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumsSpanCuspFormsBaseTupleSecondFieldStatement
import Definitions.hex_c2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemOfForallRingEquivFixed
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_42.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicCuspSectionsLeSpanAlgebraicCuspForms
import Definitions.hex_59.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KapTopLastPosRun
import Definitions.hex_0a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EasyInputs
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_e0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentSumSelfDualFramesBoundStatement
import Definitions.hex_8a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdjointFrameMatrixIntegralOfConjugateHalfStatement
import Definitions.hex_fc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLevelDatumReferenceTupleSmallField
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.IndefR.Links IsDedekindDomain NumberField GlobalTheory.ExportSeries Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels GlobalTheory.ConjTwist
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.RefDatumLev
variable {D : D7}

theorem P2M_GlobalTheory_RefDatumLev_frMapAdj_nsmul__b1d56828cade (S T : HSp D) (βS : GL (Fin S.rank) (EAf D)) (βT : GL (Fin T.rank) (EAf D)) (k : ℕ) (x : WO S T) :
    frMapAdj S T βS βT (k • x) = k • frMapAdj S T βS βT x := by sorry

alias «GlobalTheory».«RefDatumLev».«frMapAdj_nsmul'» := P2M_GlobalTheory_RefDatumLev_frMapAdj_nsmul__b1d56828cade
