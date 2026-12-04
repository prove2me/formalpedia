-- Prove2me | Theorems.hex_27.hex_a2.Thm_P2M_GlobalTheory_Cusp_WeightCommute_ratAct_mul__09896a49a23b
-- name    : P2M_GlobalTheory_Cusp_WeightCommute_ratAct_mul__09896a49a23b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:14:38.124796+00:00
-- url     : https://prove2.me/theorems/27a27ee3-f860-5a01-9ffc-830fc7994bbd
-- title:
--   P2 M Global Theory Cusp Weight Commute rat Act mul  09896a49a23b: P2 M Global Theory Cusp Weight Commute rat Act mul  09896a49a23b
-- statement:
--   The P2 M Global Theory Cusp Weight Commute rat Act mul  09896a49a23b construction uses the P2 M Global Theory Cusp Weight Commute rat Act mul  09896a49a23b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CommuteOfWittFrameWeights.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CommuteOfWittFrameWeights.lean#L26-L30

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Definitions.hex_1d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CommuteOfWittFrameWeights
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open Polynomial
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.WeightCommute
open Matrix
variable {D : D7} {V : HSp D}

theorem P2M_GlobalTheory_Cusp_WeightCommute_ratAct_mul__09896a49a23b (a b : GF V) (v : V.V) :
    GlobalTheory.Cusp.ratAct D.sp.cm V (a * b) v = GlobalTheory.Cusp.ratAct D.sp.cm V a (GlobalTheory.Cusp.ratAct D.sp.cm V b v) := by sorry

alias «GlobalTheory».«Cusp».«WeightCommute».«ratAct_mul'» := P2M_GlobalTheory_Cusp_WeightCommute_ratAct_mul__09896a49a23b
