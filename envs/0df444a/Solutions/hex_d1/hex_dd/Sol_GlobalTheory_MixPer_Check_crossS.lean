-- Prove2me | solution 1 for GlobalTheory.MixPer.Check.crossS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T20:57:51.11705+00:00
-- url     : https://prove2.me/submissions/d3204c1d-7cae-4851-bba9-0548d5a9f7cf

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
import Theorems.hex_14.hex_34.Thm_GlobalTheory_MixPer_Check_sympl_right
import Theorems.hex_75.hex_cb.Thm_GlobalTheory_MixPer_Check_splitS
import Theorems.hex_13.hex_5e.Thm_GlobalTheory_MixPer_Check_moveS
import Theorems.hex_a7.hex_4c.Thm_GlobalTheory_MixModel_HypDec_symplOH_extY_extY
import Theorems.hex_03.hex_fa.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_sympl_extAnisotropic_extAnisotropic
import Theorems.hex_8f.hex_ae.Thm_GlobalTheory_MixModel_symplOH_skew
import Theorems.hex_c5.hex_35.Thm_GlobalTheory_OrientedHeis_symplOH_add_left
import Theorems.hex_31.hex_8f.Thm_GlobalTheory_OrientedHeis_symplOH_add_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Check
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S S₀ T : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (n : GA D S) (β : Mx D S₀.rank ρ)
  (x : Mx D T.rank ρ)
namespace GlobalTheory.MixPer.Check
theorem _root_.solution (h1 : mt S n ⬝ d.jX = d.jX) (h2 : d.p0 ⬝ mt S n = d.p0 + β ⬝ d.pY) (w₀ : WO S₀ T) :
    symplOH S₀ T w₀ (ptS d T x n) = -symplOH S T (d.extY T (w₀ ⬝ β)) (d.extX T x) := by
  have h := sympl_right S T n (d.ext0 T w₀) (d.extX T x)
  have z : symplOH S T (d.ext0 T w₀) (d.extX T x) = 0 := by rw [symplOH_skew, d.wittDecomp_sympl_extIsotropic_extAnisotropic, neg_zero]
  have z' : symplOH S T (d.ext0 T w₀) (d.extY T (etaS d n x)) = 0 := by
    rw [symplOH_skew, d.wittDecomp_sympl_extDual_extAnisotropic, neg_zero]
  rw [splitS d n x h1, moveS d n β h2, z, GlobalTheory.OrientedHeis.symplOH_add_left, GlobalTheory.OrientedHeis.symplOH_add_right,
    GlobalTheory.OrientedHeis.symplOH_add_right, GlobalTheory.OrientedHeis.symplOH_add_right, GlobalTheory.OrientedHeis.symplOH_add_right, z, z',
    d.wittDecomp_sympl_extAnisotropic_extAnisotropic, d.symplOH_extY_extY, d.wittDecomp_sympl_extDual_extAnisotropic, zero_add, zero_add, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h
end GlobalTheory.MixPer.Check
