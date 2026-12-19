-- Prove2me | solution 1 for ChoresWMMS.wmms_threshold_ptas_polytime
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:23:05.637138+00:00
-- url     : https://prove2.me/submissions/e3f9f464-1a0c-4280-a42e-c8058b8c9e47
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_2e.hex_87.Thm_ChoresWMMS_wmms_ptas_polytime
import Theorems.hex_82.hex_46.Thm_ChoresWMMS_threshold_scale_polytime
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp

open ChoresWMMS ChoresWMMS.RatInstance

theorem solution (c : ℚ) (δ : ℝ) (hc : 1 ≤ c) (hδ : 0 < δ) :
    ∃ P : List Bool → List Bool, CookPvsNP.PolyTimeComputable P ∧
      ∀ (I : RatInstance) (α : ℚ), I.toInstance.Valid → 1 ≤ α →
        ∃ T : Fin (I.nPred + 1) → ℚ,
          P (I.code ++ encRat α) = I.code ++ (List.finRange (I.nPred + 1)).flatMap (fun i => encRat (T i)) ∧
          ∀ i, ((min α c : ℚ) : ℝ) * WMMS I.toInstance i ≤ T i ∧
            (T i : ℝ) ≤ ((min α c : ℚ) : ℝ) * (1 + δ) * WMMS I.toInstance i := by
  obtain ⟨P, hPpoly, hP⟩ := wmms_ptas_polytime δ hδ
  obtain ⟨Sc, hSpoly, hS⟩ := threshold_scale_polytime c
  refine ⟨Sc ∘ P, CookPvsNP.polyTimeComputable_comp P Sc hPpoly hSpoly, ?_⟩
  intro I α hI hα
  obtain ⟨μ, hPμ, hμ⟩ := hP I α hI
  refine ⟨fun i => min α c * μ i, by rw [Function.comp_apply, hPμ, hS], fun i => ?_⟩
  have hm : (0 : ℝ) ≤ ((min α c : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ min α c := le_min (by linarith) (by linarith)
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := hμ i
  push_cast at hm ⊢
  constructor
  · exact mul_le_mul_of_nonneg_left h1 hm
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hm
