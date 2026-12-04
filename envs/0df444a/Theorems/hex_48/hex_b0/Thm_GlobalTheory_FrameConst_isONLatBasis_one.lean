-- Prove2me | Theorems.hex_48.hex_b0.Thm_GlobalTheory_FrameConst_isONLatBasis_one
-- name    : GlobalTheory.FrameConst.isONLatBasis_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:04:50.63659+00:00
-- url     : https://prove2.me/theorems/48b07365-09d2-524f-9f4a-8e0547ad8e49
-- title:
--   Frame Const: is ONLat Basis one
-- statement:
--   The Frame Const construction uses the is ONLat Basis one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGenReadsOfUnitAt.lean#L182-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGenReadsOfUnitAt.lean#L182-L199

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_42.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGenReads
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdentityClassLatticeEqSelfDualFrameLattice
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_b7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGenReadsOfUnitAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
  Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FrameConst
variable {D : D7}

theorem GlobalTheory.FrameConst.isONLatBasis_one {i : Fin D.R.m} (h : VStd D i) : GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues.IsONLatBasis (Vc D i) 1 := by sorry
