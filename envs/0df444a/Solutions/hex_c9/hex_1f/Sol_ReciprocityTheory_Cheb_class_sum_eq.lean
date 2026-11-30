-- Prove2me | solution 1 for ReciprocityTheory.Cheb.class_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:55:15.49175+00:00
-- url     : https://prove2.me/submissions/a4c6816d-01d0-45a8-ba9d-ee9332d4f660

import Definitions.hex_07.hex_d3.Def_ReciprocityTheory_Chebotarev_NormGsEmbZLe
import Definitions.hex_0d.hex_40.Def_ReciprocityTheory_Chebotarev_RpowNegFinrankSubOne
import Definitions.hex_d7.hex_5c.Def_ReciprocityTheory_Chebotarev_IdealLat
import Definitions.hex_73.hex_20.Def_ReciprocityTheory_Chebotarev_MeanZero
import Definitions.hex_ff.hex_19.Def_ReciprocityTheory_Chebotarev_LatSum
import Definitions.hex_42.hex_7a.Def_ReciprocityTheory_Chebotarev_KHoldA
import Theorems.hex_0a.hex_56.Thm_ReciprocityTheory_Cheb_Hfun_mul
import Theorems.hex_8f.hex_fe.Thm_ReciprocityTheory_Cheb_uphi_Hfun_span
import Theorems.hex_cf.hex_5b.Thm_ReciprocityTheory_Cheb_tsum_class_eq_latSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.Units Set
open scoped Classical
open ReciprocityTheory ReciprocityTheory.Cheb
noncomputable section
variable {E : Type} [Field E] [NumberField E]
namespace ReciprocityTheory.Cheb
theorem _root_.solution {l : ℕ} (χ : DirichletCharacter ℂ l) (b c : NZIdeal E) (s : ℝ)
    (hg : Summable (gfun χ c s)) :
    ∑' a : NZIdeal E, (if cls a * cls b = 1 then gfun χ c s a else 0) =
      ((torsionOrder E : ℕ) : ℂ)⁻¹ * ((Ideal.absNorm b.1 : ℕ) : ℂ) ^ (s : ℂ) *
        ∑' α : b.1, cfun χ b.1 c.1 (embZ (α : 𝓞 E)) * Gs χ s (embZ (α : 𝓞 E)) := by
  have h := tsum_class_eq_latSum b (Hfun χ b c s) (by simpa only [Hfun_mul] using hg)
  simp only [Hfun_mul] at h
  rw [h]
  simp_rw [uphi_Hfun_span]
  rw [tsum_mul_left, mul_assoc]
end ReciprocityTheory.Cheb
