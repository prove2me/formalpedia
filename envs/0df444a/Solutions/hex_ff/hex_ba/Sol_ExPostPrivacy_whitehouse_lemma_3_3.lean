-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_lemma_3_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:28:43.494907+00:00
-- url     : https://prove2.me/submissions/cee125e3-e790-498c-9e32-f5c18304ae2e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_6e.hex_d6.Thm_ExPostPrivacy_whitehouse_proposition_B_1
import Theorems.hex_53.hex_f2.Thm_ExPostPrivacy_whitehouse_lemma_B_5

open MeasureTheory ProbabilityTheory ExPostPrivacy
open scoped ENNReal NNReal
noncomputable section
variable {d : ℕ}

private def ratioAt (T : Clock d) (a b : Vec d) (y : Report d) : ℝ≥0∞ :=
  ENNReal.ofReal (normalAt a (whenSeen T y) (y.2 y.1) / normalAt b (whenSeen T y) (y.2 y.1))

private theorem ratioAt_meas (T : Clock d) (a b : Vec d) : Measurable (ratioAt T a b) := by
  apply measurable_from_prod_countable_right
  intro n
  have hm := T.meas n
  simp only [ratioAt, whenSeen, normalAt, square]
  fun_prop

private theorem ratioAt_prefix {Ω : Type} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → Vec d)
    (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d) (a b : Vec d) (n : ℕ) :
    (sequenceLaw T B μ a).map (clip n) =
      ((sequenceLaw T B μ b).map (clip n)).withDensity (fun y => ratioAt T a b (n,y)) := by
  have hm : Measurable (fun y => ratioAt T a b (n,y)) :=
    (ratioAt_meas T a b).comp measurable_prodMk_left
  have hb : Measurable (fun y : Trace d => ENNReal.ofReal
        (normalAt b (T.time n y) (y n) / normalAt 0 (T.time 0 y) (y 0))) := by
    have hm0 := T.meas 0
    have hmn := T.meas n
    unfold normalAt square
    fun_prop
  rw [whitehouse_lemma_B_5 B μ hB, whitehouse_lemma_B_5 B μ hB, ← withDensity_mul _ hb hm]
  apply congrArg (referenceLaw T n).withDensity
  funext y
  simp only [Pi.mul_apply, ratioAt, whenSeen]
  have hpos : 0 < (T.time n y : ℝ) := T.pos n y
  have hpos0 : 0 < (T.time 0 y : ℝ) := T.pos 0 y
  have hn : 0 < normalAt b (T.time n y) (y n) := by unfold normalAt; positivity
  have hz : 0 < normalAt 0 (T.time 0 y) (y 0) := by unfold normalAt; positivity
  rw [← ENNReal.ofReal_mul (div_pos hn hz).le]
  congr 1
  field_simp

theorem solution {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d)
    (s : Stop d) (a b : Vec d) :
    Relative (stopped T B μ s a) (stopped T B μ s b) T a b ∧
    ∀ n, let P := (sequenceLaw T B μ a).map (clip n)
         let Q := (sequenceLaw T B μ b).map (clip n)
         P ≪ Q ∧ Q ≪ P ∧ ∀ᵐ y ∂P, P.rnDeriv Q y = ENNReal.ofReal
           (normalAt a (T.time n y) (y n) / normalAt b (T.time n y) (y n)) := by
  haveI : IsProbabilityMeasure μ := hB.1
  have general {Y : Type} [MeasurableSpace Y] (P Q : Measure Y) [IsFiniteMeasure Q]
      (f g : Y → ℝ≥0∞) (hf : Measurable f)
      (hp : P = Q.withDensity f) (hq : Q = P.withDensity g) :
      P ≪ Q ∧ Q ≪ P ∧ ∀ᵐ y ∂P, P.rnDeriv Q y = f y := by
    have h : P ≪ Q := hp ▸ withDensity_absolutelyContinuous _ _
    refine ⟨h, hq ▸ withDensity_absolutelyContinuous _ _, h.ae_le ?_⟩
    rw [hp]
    exact Measure.rnDeriv_withDensity Q hf
  constructor
  · haveI : IsFiniteMeasure (stopped T B μ s b) := by unfold stopped sequenceLaw; infer_instance
    exact general _ _ (ratioAt T a b) (ratioAt T b a) (ratioAt_meas T a b)
      (whitehouse_proposition_B_1 B μ hB T s a b) (whitehouse_proposition_B_1 B μ hB T s b a)
  · intro n
    haveI : IsFiniteMeasure ((sequenceLaw T B μ b).map (clip n)) := by unfold sequenceLaw; infer_instance
    exact general _ _ (fun y => ratioAt T a b (n,y)) (fun y => ratioAt T b a (n,y))
      ((ratioAt_meas T a b).comp measurable_prodMk_left)
      (ratioAt_prefix B μ hB T a b n) (ratioAt_prefix B μ hB T b a n)
