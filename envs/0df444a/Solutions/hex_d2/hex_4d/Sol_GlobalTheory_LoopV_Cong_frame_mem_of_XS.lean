-- Prove2me | solution 1 for GlobalTheory.LoopV.Cong.frame_mem_of_XS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:37:26.496913+00:00
-- url     : https://prove2.me/submissions/1889d1fb-dfc4-4bfa-843b-ccd672a5aeaf

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_7f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLattice
import Definitions.hex_b3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometry
import Theorems.hex_01.hex_f0.Thm_GlobalTheory_LoopV_Cong_frame_cast
import Theorems.hex_cf.hex_de.Thm_GlobalTheory_LoopV_Cong_frame_last
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cong
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LoopV.Cong
theorem _root_.solution (D : D7) (Λ : LatV D) {T : D.host.E} (F : LFlag (hS D) D.R.rS T) (hz : F.fl.z ∈ Λ)
    (hX : XLam Λ F = XS D F.fl) (b : Fin (D.R.rS + 1)) : frame F b ∈ Λ := by
  refine Fin.lastCases ?_ (fun i => ?_) b
  · rw [frame_last]; exact hz
  · rw [frame_cast]
    have hIne : (Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) (differentIdeal ℤ (𝓞 D.host.F))) ≠ ⊥ := by
      rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
      exact differentIdeal_ne_bot
    have h1mem : (1 : D.host.E) ∈ (ddS D ^ (-((D.R.rS : ℤ) - ((i : ℕ) : ℤ))) :
        FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) := by
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (D.R.rS : ℤ) - ((i : ℕ) : ℤ) = k := ⟨D.R.rS - i, by have := i.2; omega⟩
      rw [hk, _root_.zpow_neg, _root_.zpow_natCast]
      unfold ddS
      rw [← FractionalIdeal.coeIdeal_pow]
      have hne : (((Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) (differentIdeal ℤ (𝓞 D.host.F))) ^ k :
          Ideal (𝓞 D.host.E)) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) ≠ 0 :=
        FractionalIdeal.coeIdeal_ne_zero.mpr (pow_ne_zero _ hIne)
      rw [FractionalIdeal.mem_inv_iff hne]
      intro y hy
      rw [one_mul]
      exact FractionalIdeal.coeIdeal_le_one hy
    have h1 : F.fl.e i ∈ XS D F.fl := Submodule.subset_span ⟨i, 1, h1mem, (one_smul _ _).symm⟩
    rw [← hX] at h1
    exact h1.1
end GlobalTheory.LoopV.Cong
