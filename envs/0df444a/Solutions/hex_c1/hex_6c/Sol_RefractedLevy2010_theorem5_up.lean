-- Prove2me | solution 1 for RefractedLevy2010.theorem5_up
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:30:49.208871+00:00
-- url     : https://prove2.me/submissions/15fa3662-51f3-4e2a-a99e-577edb94542b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_f1.hex_df.Thm_RefractedLevy2010_Bridges_oneSidedUpperPositive
import Theorems.hex_23.hex_48.Thm_RefractedLevy2010_Bridges_scalePairDiscountConvergence
import Theorems.hex_db.hex_ef.Thm_RefractedLevy2010_Bridges_discountRootConvergence
import Theorems.hex_1c.hex_75.Thm_RefractedLevy2010_Bridges_exitValueDiscountLimit
import Theorems.hex_4c.hex_82.Thm_RefractedLevy2010_Bridges_refractionHConvergence
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p : ℝ) (hp : IsRoot X.ψ q p)
    (a : ℝ) (hx : x ≤ a) (hb : b ≤ a) :
    exitValue P q (upper U a) Set.univ = h V δ b p x / h V δ b p a := by
  classical
  letI := X.isProbability
  by_cases hq0 : 0 < q
  · exact Bridges.oneSidedUpperPositive X hcomplete δ b a x q hδ hx hb hq0 W V hW hV p hp U hU
  have he : q = 0 := le_antisymm (le_of_not_gt hq0) hq
  subst q
  let qn (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hpn0 (n : ℕ) : 0 < qn n := by dsimp only [qn]; positivity
  have hqn (n : ℕ) : 0 ≤ qn n ∧ qn n ≤ 1 :=
    ⟨(hpn0 n).le,(div_le_one (by positivity : 0 < (n : ℝ)+1)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩
  have hLim : Tendsto qn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Wn Vn pn rn hWn hVn hpn hrn hRoots using
    (fun n => RefractedLevy2010.scalePair X δ hδ (qn n) (hqn n).1)
  have hRoot := Bridges.discountRootConvergence X δ 0 hδ le_rfl qn (fun n => (hqn n).1) hLim p pn hp hpn
  obtain ⟨_,_,hUV⟩ := Bridges.scalePairDiscountConvergence X δ 0 1 hδ le_rfl zero_le_one
    qn hqn hLim W V hW hV Wn Vn hWn hVn
  have hPert (t : ℝ) : Tendsto (fun n => h (Vn n) δ b (pn n) t) atTop (𝓝 (h V δ b p t)) :=
    Bridges.refractionHConvergence V Vn p pn δ b t hRoot hV.1 (fun n => (hVn n).1)
      hV.2.2.1 (fun n => (hVn n).2.2.1)
      (fun x y hx _ => (hUV _ (fun _ h => hx.trans h.1) isCompact_Icc).2)
  have hVnon := (Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).2.2
  have ha : 0 < h V δ b p a := by
    unfold h
    exact (Real.exp_pos _).trans_le (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hδ.1.le hp.1.1) (intervalIntegral.integral_nonneg hb
        (fun _ _ => mul_nonneg (Real.exp_pos _).le (hVnon _)))))
  have hTs := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 a).1
  have hTm := hTs.measurable.mono hTs.measurableSpace_le le_rfl
  have hE := Bridges.exitValueDiscountLimit P (upper U a) hTm 0 qn (fun n => (hqn n).1) hLim
  have h' := (hPert x).div (hPert a) ha.ne'
  have H (n : ℕ) : exitValue P (qn n) (upper U a) Set.univ =
      h (Vn n) δ b (pn n) x / h (Vn n) δ b (pn n) a :=
    Bridges.oneSidedUpperPositive X hcomplete δ b a x (qn n) hδ hx hb (hpn0 n)
      (Wn n) (Vn n) (hWn n) (hVn n) (pn n) (hpn n) U hU
  exact tendsto_nhds_unique hE (h'.congr fun n => (H n).symm)
