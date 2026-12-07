-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_killed_levy_normalized_exponential_martingale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:20:02.71836+00:00
-- url     : https://prove2.me/submissions/a87a02b7-4225-4d71-8060-81b8ca18c065

import Theorems.hex_0f.hex_b6.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_levy_exponential_history_multiplier
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (x : ℝ) (hExp : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (q : Time) :
    let V (t : Time) (w : Ω) : ℝ × ℝ :=
      (X.path t w, if (t : Mass) < kill w then (0 : ℝ) else 1)
    let L (t : Time) (w : Ω) : ℝ :=
      if (t : Mass) < kill w then Real.exp (-((q : ℝ)*X.path t w)) else 0
    ∃ F : Filtration Time m,
      (∀ s, F s = MeasurableSpace.comap
        (fun w (r : {a : Time // a ≤ s}) => V r.1 w) inferInstance) ∧
      (∀ t, Integrable (L t) (X.law x)) ∧
      Martingale (fun (t : Time) w => Real.exp (-((t : ℝ)*Mechanism.psi T q)) * L t w) F (X.law x) := by
  let V (t : Time) (w : Ω) : ℝ × ℝ :=
    (X.path t w, if (t : Mass) < kill w then (0 : ℝ) else 1)
  let L (t : Time) (w : Ω) : ℝ :=
    if (t : Mass) < kill w then Real.exp (-((q : ℝ)*X.path t w)) else 0
  let P := X.law x
  let ψ := Mechanism.psi T q
  let pref (s : Time) := fun w (r : {a : Time // a ≤ s}) => V r.1 w
  let N (s : Time) := MeasurableSpace.comap (pref s) inferInstance
  let M := fun (t : Time) w => Real.exp (-((t : ℝ)*ψ)) * L t w
  have hV (t : Time) : Measurable (V t) :=
    (X.coordinate_measurable t).prodMk
      (Measurable.ite (measurableSet_lt measurable_const hM) measurable_const measurable_const)
  have hNm (t : Time) : N t ≤ m :=
    measurable_iff_comap_le.1 (measurable_pi_lambda _ fun r => hV r.1)
  have hMono : Monotone N := by
    intro s t hst
    apply measurable_iff_comap_le.1
    refine @measurable_pi_lambda Ω _ (fun _ => ℝ × ℝ) (N t) _ (pref s) (fun r => ?_)
    exact Measurable.of_comap_le
      (MeasurableSpace.comap_le_comap_pi
        (g := fun a : {a : Time // a ≤ t} => V a.1) ⟨r.1,r.2.trans hst⟩)
  let F : Filtration Time m := ⟨N,hMono,hNm⟩
  have hv (t : Time) : Measurable[F t] (V t) :=
    Measurable.of_comap_le
      (MeasurableSpace.comap_le_comap_pi
        (g := fun a : {a : Time // a ≤ t} => V a.1) ⟨t,le_rfl⟩)
  have hL (t : Time) : Measurable[F t] (L t) := by
    let D (z : ℝ × ℝ) : ℝ := if z.2 = 0 then Real.exp (-((q : ℝ)*z.1)) else 0
    have hD : Measurable D := by
      unfold D
      apply Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) _ measurable_const
      fun_prop
    have hEq : L t = D ∘ V t := by
      funext w
      by_cases hw : (t : Mass) < kill w <;> simp [L,D,V,hw]
    rw [hEq]
    exact hD.comp (hv t)
  have hLm (t : Time) : Measurable (L t) := (hL t).mono (F.le t) le_rfl
  have hL0 (t : Time) (w : Ω) : 0 ≤ L t w := by unfold L; split_ifs <;> positivity
  have hI0 (t : Time) : Integrable (L t) P := by
    let R := fun w => if (t : Mass) < kill w then
      Real.exp (-((q : ℝ)*(X.path t w-x))) else 0
    have hR : Measurable R := Measurable.ite (measurableSet_lt measurable_const hM)
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul ((X.coordinate_measurable t).sub_const x)).neg)) measurable_const
    have hR0 (w : Ω) : 0 ≤ R w := by unfold R; split_ifs <;> positivity
    have hRint : Integrable R P := by
      apply (lintegral_ofReal_ne_top_iff_integrable hR.aestronglyMeasurable
        (Eventually.of_forall hR0)).1
      have hh : (∫⁻ w, ENNReal.ofReal (R w) ∂P) =
          ENNReal.ofReal (Real.exp ((t : ℝ)*ψ)) := by
        rw [← hK x t q]
        apply lintegral_congr
        intro w
        by_cases H : (t : Mass) < kill w <;> simp [R,H]
      rw [hh]
      exact ENNReal.ofReal_ne_top
    have hEq : L t = fun w => Real.exp (-((q : ℝ)*x)) * R w := by
      funext w
      by_cases hw : (t : Mass) < kill w
      · simp only [L,R,if_pos hw,← Real.exp_add]
        congr 1
        ring
      · simp [L,R,hw]
    rw [hEq]
    exact hRint.const_mul _
  have hMsm (t : Time) : StronglyMeasurable[F t] (M t) :=
    (measurable_const.mul (hL t)).stronglyMeasurable
  have hIM (t : Time) : Integrable (M t) P := (hI0 t).const_mul _
  have hStep (s d : Time) (A : Set Ω) (hA : MeasurableSet[F s] A) :
      ∫ w in A, L (s+d) w ∂P =
        Real.exp ((d : ℝ)*ψ) * ∫ w in A, L s w ∂P := by
    obtain ⟨B,hB,e⟩ := MeasurableSpace.measurableSet_comap.1 hA
    have H := Kyprianou.Ch10.LampertiRepair.actual_killed_levy_exponential_history_multiplier X hX T kill hM hI hK x hExp s d q B hB
    change (∫⁻ w in pref s ⁻¹' B,
        (if ((s+d : Time) : Mass) < kill w then ENNReal.ofReal (Real.exp (-((q : ℝ)*X.path (s+d) w))) else 0) ∂P) =
        ENNReal.ofReal (Real.exp ((d : ℝ)*ψ)) * (∫⁻ w in pref s ⁻¹' B,
          (if (s : Mass) < kill w then ENNReal.ofReal (Real.exp (-((q : ℝ)*X.path s w))) else 0) ∂P) at H
    rw [e] at H
    have hEnc (r : Time) : (fun w => ENNReal.ofReal (L r w)) =
        fun w => if (r : Mass) < kill w then ENNReal.ofReal (Real.exp (-((q : ℝ)*X.path r w))) else 0 := by
      funext w
      by_cases hw : (r : Mass) < kill w <;> simp [L,hw]
    rw [← hEnc (s+d), ← hEnc s] at H
    simp only [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hL0 _))
      (hLm _).aestronglyMeasurable, H,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  refine ⟨F,fun _ => rfl,hI0,hMsm,?_⟩
  intro s t hs
  haveI : IsProbabilityMeasure P := X.probability x
  exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hIM t)
    (fun _ _ _ => (hIM s).integrableOn) (fun A hA _ => by
      let d := t-s
      have he : s+d=t := add_tsub_cancel_of_le hs
      have H := hStep s d A hA
      rw [he] at H
      change ∫ w in A, Real.exp (-((s : ℝ)*ψ))*L s w ∂P =
        ∫ w in A, Real.exp (-((t : ℝ)*ψ))*L t w ∂P
      rw [integral_const_mul,integral_const_mul,H,← mul_assoc,← Real.exp_add]
      congr 2
      have E := congrArg (fun p : Time => (p : ℝ)) he
      simp only [NNReal.coe_add] at E
      rw [← E]
      ring) (hMsm s).aestronglyMeasurable).symm
