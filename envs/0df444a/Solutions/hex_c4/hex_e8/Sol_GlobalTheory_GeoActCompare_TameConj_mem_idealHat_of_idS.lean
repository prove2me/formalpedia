-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.TameConj.mem_idealHat_of_idS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:57:47.964791+00:00
-- url     : https://prove2.me/submissions/118f842d-2000-43f2-812f-316b1d6a111e

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProduct
import Theorems.hex_0b.hex_9c.Thm_GlobalTheory_GeoActCompare_TameConj_swapAE_injective
import Theorems.hex_35.hex_45.Thm_GlobalTheory_GeoActCompare_TameConj_tmul_mem_intAE
import Theorems.hex_ed.hex_fc.Thm_GlobalTheory_GeoActCompare_TameConj_mul_mem_idealHat
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_8d.hex_12.Thm_GlobalTheory_IdemSupport_finPart_cA_mem
import Theorems.hex_c8.hex_83.Thm_GlobalTheory_IdemSupport_mem_intAE_iff
import Theorems.hex_9f.hex_02.Thm_GlobalTheory_IdemSupport_parts_cA
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare GlobalTheory.GeoActCompare.TameConj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (idealHat CongMod)
open GlobalTheory.IdemSupport (mem_intAE_iff parts_cA finPart_cA_mem)
variable {D : D7}
namespace GlobalTheory.GeoActCompare.TameConj
theorem _root_.solution {I : Ideal (𝓞 D.host.E)} {s : LatticeBasisLifts.OAf D} (hs : s ∈ Formalism.L2.DIV.idS D.host.F I) :
    ∀ z : Af D.host.F ⊗[D.host.F] D.host.E, swapAE D z = (s : EAf D) → z ∈ idealHat D I := by
  have hb : Function.Surjective (swapAE D) :=
    (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E).surjective
  induction hs using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨b, hb, rfl⟩ := hw
    intro z hz
    refine AddSubgroup.subset_closure ⟨b, hb, 1, tmul_mem_intAE 1, ?_⟩
    rw [mul_one]
    exact swapAE_injective hz
  | zero =>
    intro z hz
    rw [show z = 0 from swapAE_injective (hz.trans (swapAE D).map_zero.symm)]
    exact zero_mem _
  | add a b _ _ h1 h2 =>
    intro z hz
    obtain ⟨p, hp⟩ := hb (a : EAf D)
    obtain ⟨q, hq⟩ := hb (b : EAf D)
    rw [show z = p + q from swapAE_injective (by rw [RingHom.map_add, hp, hq]; exact hz)]
    exact add_mem (h1 p hp) (h2 q hq)
  | smul a b _ h2 =>
    intro z hz
    obtain ⟨p, hp⟩ := hb (a : EAf D)
    obtain ⟨q, hq⟩ := hb (b : EAf D)
    rw [show z = q * p from swapAE_injective (by rw [RingHom.map_mul, hp, hq, mul_comm]; exact hz)]
    exact mul_mem_idealHat (h2 q hq) ((mem_intAE_iff p).2 (hp ▸ a.2))
end GlobalTheory.GeoActCompare.TameConj
