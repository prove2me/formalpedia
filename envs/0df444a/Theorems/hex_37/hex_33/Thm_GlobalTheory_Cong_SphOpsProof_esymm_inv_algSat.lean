-- Prove2me | Theorems.hex_37.hex_33.Thm_GlobalTheory_Cong_SphOpsProof_esymm_inv_algSat
-- name    : GlobalTheory.Cong.SphOpsProof.esymm_inv_algSat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:42:42.565894+00:00
-- url     : https://prove2.me/theorems/373344ae-3c99-5d24-beda-09308d7e05a5
-- title:
--   Sph Ops Proof: esymm inv alg Sat
-- statement:
--   The Sph Ops Proof construction uses the esymm inv alg Sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SphericalOperatorsExist.lean#L126-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SphericalOperatorsExist.lean#L126-L136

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
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_a4.hex_53.Thm_GlobalTheory_ElementarySymmetricInverse_esymm_inv_algSat
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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

theorem GlobalTheory.Cong.SphOpsProof.esymm_inv_algSat {q : ℕ} (hq : q ≠ 0) {a : ℕ} {B : Multiset ℂˣ} (hB : B.card = a) {j : ℕ} (hj : j ≤ a)
    (hne : satEig q a B a ≠ 0) :
    ((UpperTheory.V.Af.algSat a q B).map (·⁻¹)).esymm j =
      (UpperTheory.V.Af.algSat a q B).esymm (a - j) * (((q : ℂ) ^ a.choose 2)⁻¹ * (satEig q a B a)⁻¹) := by sorry
