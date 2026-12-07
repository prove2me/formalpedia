-- Prove2me | Theorems.hex_04.hex_62.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFPB_arc_add__0c8c2d2865f1
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFPB_arc_add__0c8c2d2865f1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:53:01.80159+00:00
-- url     : https://prove2.me/theorems/04624259-efee-5f88-aa1b-fda1dd118727
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFPB arc add  0c8c2d2865f1: P2 M Positivity Theory Siegel Weil Formula KFPB arc add  0c8c2d2865f1
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFPB arc add  0c8c2d2865f1 construction uses the P2 M Positivity Theory Siegel Weil Formula KFPB arc add  0c8c2d2865f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/PolynomialGaussianIntegrals/ContinuousLoc.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/PolynomialGaussianIntegrals/ContinuousLoc.lean#L46-L52

import Definitions.hex_3f.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_JnArcFin
import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_cd.hex_bb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_PolynomialGaussianIntegrals_ContinuousLoc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFPB
open PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KFPB_arc_add__0c8c2d2865f1 (R : RD d) (X Y : Mx F E d.m d.n) : arc R (X + Y) = arc R X + arc R Y := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFPB».«arc_add'» := P2M_PositivityTheory_SiegelWeilFormula_KFPB_arc_add__0c8c2d2865f1
