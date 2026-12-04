-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.TameConj.mul_mem_idealHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:48:49.053143+00:00
-- url     : https://prove2.me/submissions/12f06f78-92c5-49e3-b5ad-5dc3eeb2b8fb

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProduct
import Theorems.hex_55.hex_ab.Thm_GlobalTheory_GeoActCompare_TameConj_mul_mem_intAE
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_8d.hex_12.Thm_GlobalTheory_IdemSupport_finPart_cA_mem
import Theorems.hex_c8.hex_83.Thm_GlobalTheory_IdemSupport_mem_intAE_iff
import Theorems.hex_9f.hex_02.Thm_GlobalTheory_IdemSupport_parts_cA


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
theorem _root_.solution {I : Ideal (𝓞 D.host.E)} {y z : Af D.host.F ⊗[D.host.F] D.host.E}
    (hz : z ∈ idealHat D I) (hy : y ∈ intAE D) : z * y ∈ idealHat D I := by
  induction hz using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨b, hb, t, ht, rfl⟩ := hw
    exact AddSubgroup.subset_closure ⟨b, hb, t * y, mul_mem_intAE ht hy, mul_assoc _ _ _⟩
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | neg a _ ha => rw [neg_mul]; exact neg_mem ha
end GlobalTheory.GeoActCompare.TameConj
