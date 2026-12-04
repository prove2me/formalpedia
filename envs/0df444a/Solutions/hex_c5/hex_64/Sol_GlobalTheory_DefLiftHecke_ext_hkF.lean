-- Prove2me | solution 1 for GlobalTheory.DefLiftHecke.ext_hkF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:07:47.445893+00:00
-- url     : https://prove2.me/submissions/939ac86f-9fa9-4e07-9d40-c3d6d0a4a57c

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_fd.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaIntegralVacuumIntertwinesSphericalHecke
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
import Definitions.hex_51.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevelsStatement
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_8b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnThetaDefinite
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicitySpaceEqZeroOfApplyNonzeroTensorZero
import Definitions.hex_12.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHecke
import Theorems.hex_bf.hex_91.Thm_GlobalTheory_DefLiftHecke_rep_mem_GfC
import Theorems.hex_95.hex_81.Thm_GlobalTheory_DefLiftHecke_ext_mul
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_b7.hex_ad.Thm_GlobalTheory_AutFunCounterexample_ext_mul
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace ComplexOrder
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefLiftHecke
variable {D : D7}
namespace GlobalTheory.DefLiftHecke
theorem _root_.solution {V : HSp D} (c : CoefA V) (hc : c.Is) (P : Pl D.host.E) (z : List ℤ →₀ ℂ) (f : Bridge.Gf V → c.W)
    (h : GA D V) :
    c.ext (hkF V P z f) h = ∑ d ∈ z.support, z d • ∑ a ∈ Hk3.rep V P d, c.ext f (h * a) := by
  have e : c.ext (hkF V P z f) h = c.ρ h⁻¹ (∑ d ∈ z.support, z d • ∑ a ∈ Hk3.rep V P d,
    f ((finHom V).rangeRestrict h * (finHom V).rangeRestrict a)) := rfl
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, map_sum, Finset.sum_congr rfl fun a ha => ext_mul c hc f (rep_mem_GfC V P d a ha) h]
end GlobalTheory.DefLiftHecke
