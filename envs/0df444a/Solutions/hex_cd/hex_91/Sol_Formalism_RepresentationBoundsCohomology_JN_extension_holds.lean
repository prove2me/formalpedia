-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.extension_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:41:00.429968+00:00
-- url     : https://prove2.me/submissions/836ace9c-de45-4de2-a4d2-785d3f0f0a00

import Definitions.hex_62.hex_c4.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_Statement
import Definitions.hex_b3.hex_46.Def_Formalism_WachLatticeTwists_WachProductBases_WachConsequencesFurther
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
import Theorems.hex_96.hex_81.Thm_Formalism_RepresentationBoundsCohomology_JN_short_exact_sequence_holds
import Theorems.hex_73.hex_85.Thm_Formalism_RepresentationBoundsCohomology_JN_product_unique_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution : StatExt := by
  intro ℓ _ A _ _ S ι _ pr D _ _ _ _ W M₀ V Hh _ _ cl Hf M h H hR hD hV hP2 hP5 hL hM hH hE κ hκ
  obtain ⟨Dp, Dt, i1, i2, i3, i4, i5, i6, i7, i8, Wp, Wt, E, e, p2p, p2t, p5p, p5t, lp, lt, p6, he,
    hφe, hγe, hdict⟩ := hE κ hκ
  obtain ⟨V₀, Vp, Vt, Sq, v0, vp, vt, hi, hp, hX⟩ := short_exact_sequence_holds ℤ_[ℓ] A S ι pr D Dp Dt W Wp Wt E M h
    M₀ H hR hD hP2 p2p p2t hP5 p5p p5t hL lp lt p6 hM hH
  obtain rfl : V₀ = V := product_unique_holds _ _ S ι pr D W M₀ V₀ V v0 hV
  refine ⟨{ Dp := ι → Dp, Dt := ι → Dt, Wp := Vp, Wt := Vt, S := Sq, e := e, e_mem := ?_, φe := ?_,
            γe := ?_ }, hX, ?_⟩
  · rw [vt.1]; simpa [Submodule.mem_pi] using he
  · funext i; exact (vt.2.1 e i).trans (hφe i)
  · funext i; exact (vt.2.2 e i).trans (hγe i)
  · intro c x p h1 h2 h3
    refine hdict c x p (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · have := congrFun h1 i
      rw [hp] at this
      exact this
    · have := congrFun h2 i
      rw [hi] at this
      rw [this]
      show Vp.φ x i - x i = _
      rw [vp.2.1]
    · have := congrFun h3 i
      rw [hi] at this
      rw [this]
      show Vp.γ x i - x i = _
      rw [vp.2.2]
end Formalism.RepresentationBoundsCohomology.JN
