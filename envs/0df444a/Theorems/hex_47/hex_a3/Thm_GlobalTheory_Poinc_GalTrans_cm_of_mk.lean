-- Prove2me | Theorems.hex_47.hex_a3.Thm_GlobalTheory_Poinc_GalTrans_cm_of_mk
-- name    : GlobalTheory.Poinc.GalTrans.cm_of_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:20:02.201548+00:00
-- url     : https://prove2.me/theorems/47a319ca-dff4-5c4b-8d10-eb13bcb4ad87
-- title:
--   Gal Trans: cm of mk
-- statement:
--   The Gal Trans construction uses the cm of mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSetupLabellingTransportGaloisConjugate.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSetupLabellingTransportGaloisConjugate.lean#L41-L48

import Mathlib
import Definitions.hex_cf.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLab
import Definitions.hex_1d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonFibre
import Definitions.hex_55.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLab
import Definitions.hex_eb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeIsoOfTwoPadicAlgClUniformisationsStatement
import Definitions.hex_9a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointTransferThroughCommonGrpPullback
import Definitions.hex_ed.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedPointOverLabelPowRNEqOne
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_ee.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DeltaIsGreatest
import Definitions.hex_32.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupLabellingTransportGaloisConjugate
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.GalTrans
variable {X : Type} [AddCommGroup X]

theorem GlobalTheory.Poinc.GalTrans.cm_of_mk {N : ℕ} {x y : X}
    (h : (QuotientAddGroup.mk x : X ⧸ (nsmulAddMonoidHom N : X →+ X).range) = QuotientAddGroup.mk y) :
    CongMod N x y := by sorry
