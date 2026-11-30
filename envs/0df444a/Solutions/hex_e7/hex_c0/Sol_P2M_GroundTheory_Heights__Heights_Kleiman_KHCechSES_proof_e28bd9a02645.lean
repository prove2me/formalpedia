-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_proof_e28bd9a02645
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:32:16.353137+00:00
-- url     : https://prove2.me/submissions/a02a1f19-b505-474c-ba5f-567e501f9082

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
import Theorems.hex_a2.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_exists_sub_mem_cechBc_2a5be77ee7b7
import Theorems.hex_15.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_exists_cocycle_of_vanish_68fd469c0f24
import Theorems.hex_75.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_exists_preimage_cocycle_7b8fa5361b14
import Theorems.hex_2e.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_finite_middle_07cfe86ce4c2
import Theorems.hex_9e.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_finite_right_ee64f0a89e58
import Theorems.hex_89.hex_07.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechHc_subsingleton_iff_e4b73b8f34d0
import Theorems.hex_39.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cechMap_mem_cechZc_724219545959


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace KHCechSES
theorem _root_.solution (hSq : KH.CechDSqStatement) (hDeg : KH.CechDDegStatement) : KH.CechSESStatement := by
  intro S _ K _ _ ι _ _ M' _ _ _ _ M _ _ _ _ M'' _ _ _ _ 𝓜' 𝓜 𝓜'' g h h𝓜' h𝓜 h𝓜'' hg hh hinj hsurj hex c n
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun hS h1 h2 => ?_, fun hS h1 h2 => ?_, fun h1 => ?_,
    fun z hz h0 => ?_⟩
  · rw [H1VanishingDevissage.cechHc_subsingleton_iff] at h1 h2 ⊢
    intro z hz
    obtain ⟨z', hz', hzz⟩ := KHCechSES.exists_sub_mem_cechBc hSq hDeg h𝓜' h𝓜 h𝓜'' hg hh hinj hsurj hex hz
      (h2 (KHTheoremS.cechMap_mem_cechZc hh hz))
    have := add_mem hzz (KHCechSES.cechMap_mem_cechBc hg (h1 hz'))
    rwa [sub_add_cancel] at this
  · rw [H1VanishingDevissage.cechHc_subsingleton_iff] at h1 h2 ⊢
    intro z'' hz''
    obtain ⟨z, hz, rfl⟩ :=
      KHCechSES.exists_cocycle_of_vanish hSq hDeg h𝓜' h𝓜 h𝓜'' hg hh hinj hsurj hex h2 hz''
    exact KHCechSES.cechMap_mem_cechBc hh (h1 hz)
  · exact KHCechSES.finite_middle hSq hDeg h𝓜' h𝓜 h𝓜'' hg hh hinj hsurj hex hS c n h1 h2
  · exact KHCechSES.finite_right hSq hDeg h𝓜' h𝓜 h𝓜'' hg hh hinj hsurj hex hS c n h1 h2
  · rw [H1VanishingDevissage.cechHc_subsingleton_iff] at h1
    intro z'' hz''
    exact KHCechSES.exists_cocycle_of_vanish hSq hDeg h𝓜' h𝓜 h𝓜'' hg hh hinj hsurj hex h1 hz''
  · exact KHCechSES.exists_preimage_cocycle h𝓜' h𝓜 hg hinj hex hz h0
end KHCechSES
end GroundTheory.Heights₂.Heights.Kleiman
