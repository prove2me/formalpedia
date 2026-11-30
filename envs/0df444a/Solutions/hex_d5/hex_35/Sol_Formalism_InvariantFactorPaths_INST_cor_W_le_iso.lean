-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.INST.cor_W_le_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:28:17.982308+00:00
-- url     : https://prove2.me/submissions/8fedc6c1-d2e9-4764-a440-d2d553fb393d

import Definitions.hex_05.hex_55.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SpreadSquare
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_5d.hex_eb.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LHwrowLemmas
import Definitions.hex_c9.hex_95.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_SwappedHighestWeightNeZero
import Theorems.hex_60.hex_4b.Thm_Formalism_InvariantFactorPaths_INST_cor_W_le_pol
import Theorems.hex_42.hex_47.Thm_Formalism_InvariantFactorPaths_INST_cor_stable
import Theorems.hex_6c.hex_bb.Thm_Formalism_InvariantFactorPaths_INST_swapped_highest_weight_mem
import Theorems.hex_6c.hex_cf.Thm_Formalism_InvariantFactorPaths_INST_swapped_highest_weight_ne_zero
import Theorems.hex_bf.hex_70.Thm_Formalism_InvariantFactorPaths_INST_swapped_highest_weight_isHW
import Theorems.hex_d3.hex_97.Thm_Formalism_InvariantFactorPaths_INST_cor_line
import Theorems.hex_fb.hex_6d.Thm_Formalism_CountingSumsFrames_GlX_span_hw
import Theorems.hex_f4.hex_35.Thm_Formalism_GM_DimensionMonotonicity_GlW_gS_le
import Theorems.hex_4a.hex_c1.Thm_Formalism_GM_DimensionMonotonicity_GlW_gS_stable
import Theorems.hex_92.hex_70.Thm_Formalism_GM_DimensionMonotonicity_GlW_subset_gS
import Theorems.hex_d0.hex_d6.Thm_Formalism_InvariantFactorPaths_PW_GAe_pol_finW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.INST
open Formalism.GradedWeylDivisibility Formalism.GM.M Formalism.GM.DimensionMonotonicity Formalism.InvariantFactorPaths.PW
variable {p : ℕ} [Fact p.Prime] {r n : ℕ}
namespace Formalism.InvariantFactorPaths.INST
theorem _root_.solution (h1 : RowGlOne) (hk : RowGlDiv) (hw' : SwpWt) (hP : SwpPol) (hn : n ≤ r) (ν : Fin n → ℕ)
    (hν : Antitone ν) :
    swappedDualWeyl p r n ν ≤ IsoW (GR p r ν) (swappedDualWeyl p r n ν) (fun a => (rowNu ν a : ℤ)) := by
  obtain ⟨S, hS⟩ := GAe_pol_finW (p := p) (r := r) (vecL ν) (vecL ν) n (OrderIso.refl (Fin r)).toOrderEmbedding
  have h := Formalism.CountingSumsFrames.GlX.span_hw (GR p r ν) (cor_stable h1 ν) (S := S)
    (fun x hx => hS x (cor_W_le_pol hP ν hx)) (fun _ : Unit => swappedHighestWeight p hn ν)
    (fun _ a => (rowNu ν a : ℤ)) (fun _ => swapped_highest_weight_isHW h1 hw' hn ν hν) (fun _ => swapped_highest_weight_mem hn ν hν)
    (fun _ => swapped_highest_weight_ne_zero hn ν) (by
      intro μ v hv hh
      obtain ⟨c, rfl⟩ := cor_line hk hn ν hν μ v hv hh
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩))
  refine h.trans (iSup_le fun _ => ?_)
  refine (GR p r ν).gS_le ?_ ((GR p r ν).gS_stable _)
  rw [Set.singleton_subset_iff]
  exact (GR p r ν).subset_gS _ ⟨swapped_highest_weight_isHW h1 hw' hn ν hν, swapped_highest_weight_mem hn ν hν⟩
end Formalism.InvariantFactorPaths.INST
