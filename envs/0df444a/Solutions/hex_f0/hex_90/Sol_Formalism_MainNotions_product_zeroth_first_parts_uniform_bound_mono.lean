-- Prove2me | solution 1 for Formalism.MainNotions.product_zeroth_first_parts.uniform_bound_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:47:22.28032+00:00
-- url     : https://prove2.me/submissions/70e4b304-afc3-4658-bea9-41a85d2b9703

import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_4c.hex_91.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LogbAddOneNonneg
import Theorems.hex_3a.hex_ed.Thm_Formalism_MainNotions_product_zeroth_first_parts_kvalGe_anti
import Theorems.hex_d5.hex_4e.Thm_Formalism_MainNotions_product_zeroth_first_parts_logb_add_one_nonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_zeroth_first_parts
namespace Formalism.MainNotions.product_zeroth_first_parts
theorem _root_.solution {C C' : ℝ} (hC : C ≤ C') (h : ExportAllConjugates C) : ExportAllConjugates C' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun L hL => ⟨?_, ?_⟩, fun L hL => ?_⟩
  · intro a ha
    refine kvalGe_anti _ _ _ _ _ ?_ ((h1 L hL).1 a ha)
    have hl : 1 < L.l := (Fact.out : L.l.Prime).one_lt
    have hX : 0 ≤ (L.d : ℝ) * L.N0 * L.N1 * (Real.logb L.l a + 1) :=
      mul_nonneg (by positivity) (logb_add_one_nonneg hl ha.1)
    have hCX := mul_le_mul_of_nonneg_right hC hX
    linarith
  · intro a ha k w E hk hw hE h1' h2'
    refine kvalGe_anti _ _ _ _ _ ?_ ((h1 L hL).2 a ha k w E hk hw hE h1' h2')
    have hl : 1 < L.l := (Fact.out : L.l.Prime).one_lt
    have hX : 0 ≤ (L.d : ℝ) * L.N0 * L.N1 * (Real.logb L.l a + 1) :=
      mul_nonneg (by positivity) (logb_add_one_nonneg hl ha.1)
    have hCX := mul_le_mul_of_nonneg_right hC hX
    have h3 : C * (∑ s, w s) / (L.l : ℝ) ≤ C' * (∑ s, w s) / (L.l : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun s _ => (hw s).le)) (Nat.cast_nonneg _)
    linarith
  · intro a ha
    refine kvalGe_anti _ _ _ _ _ ?_ (h2 L hL a ha)
    have hl : 1 < L.l := (Fact.out : L.l.Prime).one_lt
    have hX : 0 ≤ (L.N0 : ℝ) * L.N1 * (Real.logb L.l a + 1) :=
      mul_nonneg (by positivity) (logb_add_one_nonneg hl ha.1)
    have hCX := mul_le_mul_of_nonneg_right hC hX
    linarith
end Formalism.MainNotions.product_zeroth_first_parts
