-- Prove2me | solution 1 for ReciprocityTheory.Cheb.exists_class_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:21:15.665128+00:00
-- url     : https://prove2.me/submissions/34e516cf-52fe-47e4-a651-f7804cb2fc89

import Definitions.hex_07.hex_d3.Def_ReciprocityTheory_Chebotarev_NormGsEmbZLe
import Definitions.hex_0d.hex_40.Def_ReciprocityTheory_Chebotarev_RpowNegFinrankSubOne
import Definitions.hex_d7.hex_5c.Def_ReciprocityTheory_Chebotarev_IdealLat
import Definitions.hex_73.hex_20.Def_ReciprocityTheory_Chebotarev_MeanZero
import Definitions.hex_ff.hex_19.Def_ReciprocityTheory_Chebotarev_LatSum
import Definitions.hex_42.hex_7a.Def_ReciprocityTheory_Chebotarev_KHoldA
import Theorems.hex_b3.hex_c8.Thm_ReciprocityTheory_Cheb_exists_F
import Theorems.hex_c9.hex_1f.Thm_ReciprocityTheory_Cheb_class_sum_eq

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
theorem _root_.solution {l : ℕ} [Fact l.Prime] (χ : DirichletCharacter ℂ l) (b c : NZIdeal E)
    (hcop : Nat.Coprime (Ideal.absNorm c.1) (l * Ideal.absNorm b.1)) :
    ∃ F : ℝ → ℂ, ContinuousOn F (Icc 1 2) ∧ ∀ s ∈ Ioc (1 : ℝ) 2, Summable (gfun χ c s) →
      ∑' a : NZIdeal E, (if cls a * cls b = 1 then gfun χ c s a else 0) =
        ((torsionOrder E : ℕ) : ℂ)⁻¹ * ((Ideal.absNorm b.1 : ℕ) : ℂ) ^ (s : ℂ) * F s := by
  obtain ⟨F, hF, hFeq⟩ := exists_F χ b c hcop
  exact ⟨F, hF, fun s hs hg => by rw [class_sum_eq χ b c s hg, hFeq s hs]⟩
end ReciprocityTheory.Cheb
