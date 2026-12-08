-- Prove2me | solution 1 for GlobalTheory.SecondBaseChar.tmul_mem_bnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:08:39.156261+00:00
-- url     : https://prove2.me/submissions/7bff5cff-0718-4ac6-a82c-bb93efd465fe

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_9d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselSecondBasePointCharacterTrivialDepthLattic
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_00.hex_d4.Thm_GlobalTheory_FunObj_Good_cpt_incA
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_FunObj_Good_valued_alg
import Theorems.hex_af.hex_ba.Thm_GlobalTheory_IdeleAA_tmul_eq
import Theorems.hex_17.hex_b8.Thm_GlobalTheory_LatVac_finPart_pair
import Theorems.hex_ae.hex_53.Thm_GlobalTheory_LatVac_infPart_pair
import Theorems.hex_eb.hex_38.Thm_GlobalTheory_StdFrames_comp_toAd
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_6e.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_bnd
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.SecondBaseChar
open GlobalTheory.StdFrames (cpt)
variable {D : D7}
namespace GlobalTheory.SecondBaseChar
theorem _root_.solution {I : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E} {α : Af D.host.F} (hα : α ∈ intAf D.host.F)
    {s : D.host.E} (hs : s ∈ I) : (pairA D.host.F 0 α) ⊗ₜ[D.host.F] s ∈ bnd I := by
  refine ⟨GlobalTheory.LatVac.infPart_pair α s, fun Q d h => ?_⟩
  have h1 : finPart D ((pairA D.host.F 0 α) ⊗ₜ[D.host.F] (1 : D.host.E)) ∈ intAE D := by
    rw [GlobalTheory.LatVac.finPart_pair]
    exact AddSubgroup.subset_closure ⟨α, hα, 1, rfl⟩
  have h2 : Valued.v (cpt (D := D) Q (toEAf D ((pairA D.host.F 0 α) ⊗ₜ[D.host.F] (1 : D.host.E)))) ≤ 1 :=
    ((GlobalTheory.StdFrames.comp_toAd D).int _).1 h1 Q
  have e : incA D d * (pairA D.host.F 0 α) ⊗ₜ[D.host.F] s =
      incA D (d * s) * (pairA D.host.F 0 α) ⊗ₜ[D.host.F] (1 : D.host.E) := by
    rw [GlobalTheory.IdeleAA.tmul_eq, GlobalTheory.IdeleAA.tmul_eq, RingHom.map_mul, RingHom.map_one]; ring
  rw [e, RingHom.map_mul, RingHom.map_mul, Valuation.map_mul, Good.cpt_incA, Good.valued_alg]
  exact mul_le_one' (h s hs) h2
end GlobalTheory.SecondBaseChar
