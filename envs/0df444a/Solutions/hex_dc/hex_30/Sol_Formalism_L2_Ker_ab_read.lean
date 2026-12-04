-- Prove2me | solution 1 for Formalism.L2.Ker.ab_read
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:55:58.030074+00:00
-- url     : https://prove2.me/submissions/6e1063b6-78bd-485e-864e-ed03c6789c96

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Theorems.hex_24.hex_1f.Thm_Formalism_L2_Ker_ab_one_div
import Theorems.hex_37.hex_bb.Thm_Formalism_L2_Ker_ab_read_int
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.Ker
theorem _root_.solution {P Q : HeightOneSpectrum (𝓞 E)} (h : P ≠ Q) (a : Eˣ) : ∃ b : Eˣ, OneAt P ((b : E) / (a : E)) ∧ OneAt Q (b : E) := by
  obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (A := 𝓞 E) (a : E)
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsE : algebraMap (𝓞 E) E s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).2 hs0
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hrs
    exact a.ne_zero hrs.symm
  have hrE : algebraMap (𝓞 E) E r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).2 hr0
  obtain ⟨b1, hb1, h11, h12⟩ := ab_read_int h hr0
  obtain ⟨b2, hb2, h21, h22⟩ := ab_read_int h hs0
  have hb1E : algebraMap (𝓞 E) E b1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).2 hb1
  have hb2E : algebraMap (𝓞 E) E b2 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).2 hb2
  refine ⟨Units.mk0 _ hb1E / Units.mk0 _ hb2E, ?_, ?_⟩
  · rw [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0, ← hrs]
    have e : algebraMap (𝓞 E) E b1 / algebraMap (𝓞 E) E b2 / (algebraMap (𝓞 E) E r / algebraMap (𝓞 E) E s) =
        (algebraMap (𝓞 E) E b1 / algebraMap (𝓞 E) E r) / (algebraMap (𝓞 E) E b2 / algebraMap (𝓞 E) E s) := by
      field_simp
    rw [e]
    exact ab_one_div h11 h21
  · rw [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0]
    exact ab_one_div h12 h22
end Formalism.L2.Ker
