-- Prove2me | Theorems.hex_21.hex_3b.Thm_GlobalTheory_Cong_SphOpsProof_normV_eq
-- name    : GlobalTheory.Cong.SphOpsProof.normV_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:20:13.491481+00:00
-- url     : https://prove2.me/theorems/213b8f3c-c1fb-5845-b4b2-58de61b9ac21
-- title:
--   Sph Ops Proof: norm V eq
-- statement:
--   The Sph Ops Proof construction uses the norm V eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SphericalOperatorsExist.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SphericalOperatorsExist.lean#L109-L110

import Mathlib
import Definitions.hex_48.hex_7c.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_HasLevel
import Definitions.hex_97.hex_fe.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_ClosedAtLConclusionOfMem
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_ed.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntPolyEsymmEqPowerSumMultiset
import Definitions.hex_9c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OpOfAevalExists
import Definitions.hex_ca.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulProd
import Definitions.hex_91.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsExist
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU GlobalTheory.CuspRep GlobalTheory.PRep
noncomputable section
open GlobalTheory GlobalTheory.Cong GlobalTheory.Cong.SphOpsProof
open GlobalTheory.LFun Formalism.UG GlobalTheory.Cong.OpPoly

theorem GlobalTheory.Cong.SphOpsProof.normV_eq {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) : normV w = qV E w := by sorry
