-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_7_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:05:29.699053+00:00
-- url     : https://prove2.me/submissions/03b38ef2-3bb8-443e-98de-0115c4bd147c

import Mathlib
import Definitions.hex_f9.hex_b5.Def_MDPFinance_Contracting_Model
import Definitions.hex_39.hex_0d.Def_MDPFinance_Contracting_Value
import Definitions.hex_a2.hex_07.Def_MDPFinance_Contracting_Bounding
import Definitions.hex_ef.hex_bc.Def_BauerleRiederMDP_Contracting_ConvergenceAssumptionC

open MeasureTheory ProbabilityTheory Filter
open MDPFinance.Contracting
open BauerleRiederMDP.Contracting (ConvergenceAssumptionC)

open BauerleRiederMDP

/-- **Theorem 7.5.1 (Howard's policy improvement)** (Bäuerle & Rieder, *Markov Decision Processes
with Applications to Finance* (2011), Theorem 7.5.1, p.212, PDF 223). Let (C) be satisfied. For a
decision rule `f ∈ F` denote `D(x, f) := {a ∈ D(x) | L J_f(x, a) > J_f(x)}`, `x ∈ E`. Then:
a) if for some measurable `E_0 ⊂ E` a decision rule `h` satisfies `h(x) ∈ D(x, f)` for `x ∈ E_0`
and `h(x) = f(x)` for `x ∉ E_0`, then `J_h ≥ J_f` and `J_h(x) > J_f(x)` for `x ∈ E_0`;
b) if `D(x, f) = ∅` for all `x ∈ E`, `J_f ≥ 0` and `T : IB → IB`, then `J_f = J_∞`, i.e. the
stationary policy `(f, f, …)` is optimal;
c) let `b` be a bounding function, `β α_b < 1` and `T : IB_b → IB_b`; if `D(x, f) = ∅` for all
`x ∈ E`, then `J_f = J_∞`.

**Formalization Note.** The model, `L`, `T`, `IB`, `IB_b`, `J_∞` and the policy values
`J_f = Jinfpi M r (f, f, …)` are the published `MDPFinance.Contracting` objects; the Integrability
Assumption (A) (`δ < ∞`) and the Convergence Assumption (C) of §7.1, standing assumptions of the
chapter, are hypotheses. `E` and `A` are arbitrary measurable spaces (the proof uses only reward
iteration, monotonicity of `T_h`, (C) and Banach's fixed point theorem). In c) `T : IB_b → IB_b` is
read with the extended-real operator `T`: for every `v ∈ IB_b`, `T v` is (the cast of) a function
of `IB_b`. The strict inequality in a) holds at every point of `E_0`. -/
theorem solution {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]
    (M : MarkovDecisionModel E A) (hA : IntegrabilityAssumptionA M)
    (hC : ConvergenceAssumptionC M) (f : E → A) (hf : IsDecisionRuleOf M f) :
    let Jf : E → EReal := Jinfpi M M.r (fun _ => f)
    let Dxf : E → Set A := fun x => {a | a ∈ M.Dx x ∧ Jf x < L M Jf (x, a)}
    -- a) improvement
    (∀ E0 : Set E, MeasurableSet E0 → ∀ h : E → A, IsDecisionRuleOf M h →
        (∀ x ∈ E0, h x ∈ Dxf x) → (∀ x, x ∉ E0 → h x = f x) →
        (∀ x, Jf x ≤ Jinfpi M M.r (fun _ => h) x) ∧
          ∀ x ∈ E0, Jf x < Jinfpi M M.r (fun _ => h) x) ∧
    -- b) no improvement, J_f ≥ 0 and T : IB → IB
    ((∀ x, Dxf x = ∅) → (∀ x, 0 ≤ Jf x) → (∀ v ∈ IB M, T M v ∈ IB M) → Jf = Jinf M) ∧
    -- c) no improvement in a contracting model with T : IB_b → IB_b
    (∀ (b : E → ℝ) (cr αb : ℝ), IsBoundingFunction M b cr αb → M.β * αb < 1 →
        (∀ v ∈ IBb b, ∃ w ∈ IBb b, T M (fun y => (v y : EReal)) = fun y => (w y : EReal)) →
        (∀ x, Dxf x = ∅) → Jf = Jinf M) := by
          intro Jf Dxf
          have hmono : ∀ (μ : Measure E) (u v : E → EReal), (∀ y, u y ≤ v y) →
              erealIntegral μ u ≤ erealIntegral μ v := by
            intro μ u v huv
            unfold erealIntegral
            apply add_le_add
            · exact_mod_cast lintegral_mono fun y => EReal.toENNReal_le_toENNReal (sup_le_sup_right (huv y) 0)
            · apply EReal.neg_le_neg_iff.mpr
              exact_mod_cast lintegral_mono fun y => EReal.toENNReal_le_toENNReal (sup_le_sup_right (EReal.neg_le_neg_iff.mpr (huv y)) 0)
          have hβ0 : (0 : EReal) ≤ (M.β : EReal) := by exact_mod_cast M.hβ0.le
          have hLmono : ∀ (u v : E → EReal), (∀ y, u y ≤ v y) → ∀ xa, L M u xa ≤ L M v xa := by
            intro u v huv xa
            unfold L
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmono _ u v huv) hβ0)
          have hJsucc : ∀ (rew : E × A → ℝ) (π : ℕ → E → A) (n : ℕ) (x : E),
              Jnpi M rew π (n+1) x = (rew (x, π 0 x) : EReal) + (M.β : EReal) *
                erealIntegral (M.Q (x, π 0 x)) (Jnpi M rew (fun k => π (k + 1)) n) := fun _ _ _ _ => rfl
          have hJzero : ∀ (rew : E × A → ℝ) (π : ℕ → E → A), Jnpi M rew π 0 = fun _ => 0 := fun _ _ => rfl
          have hmeasI : ∀ (g : E → A), Measurable g → ∀ v : E → EReal, Measurable v →
              Measurable (fun x => erealIntegral (M.Q (x, g x)) v) := by
            intro g hg v hv
            have hk : Measurable (fun x : E => (x, g x)) := measurable_id.prodMk hg
            unfold erealIntegral
            apply Measurable.add
            · apply Measurable.coe_ereal_ennreal
              exact ((hv.max measurable_const).ereal_toENNReal.lintegral_kernel (κ := M.Q)).comp hk
            · apply Measurable.neg
              apply Measurable.coe_ereal_ennreal
              exact ((hv.neg.max measurable_const).ereal_toENNReal.lintegral_kernel (κ := M.Q)).comp hk
          have hmeas : ∀ (rew : E × A → ℝ), Measurable rew → ∀ n (π : ℕ → E → A), IsPolicyOf M π →
              Measurable (Jnpi M rew π n) := by
            intro rew hrew n
            induction n with
            | zero => intro π _; rw [hJzero]; exact measurable_const
            | succ n ih =>
              intro π hπ
              have : Jnpi M rew π (n+1) = fun x => (rew (x, π 0 x) : EReal) + (M.β : EReal) *
                erealIntegral (M.Q (x, π 0 x)) (Jnpi M rew (fun k => π (k + 1)) n) := funext fun x => rfl
              rw [this]
              exact Measurable.add (hrew.comp (measurable_id.prodMk (hπ 0).1)).coe_real_ereal
                (Measurable.const_mul (hmeasI _ (hπ 0).1 _ (ih _ (fun k => hπ (k+1)))) _)
          have hrpm : Measurable (fun p : E × A => max (M.r p) 0) := M.hr_meas.max measurable_const
          have hInn : ∀ (μ : Measure E) (v : E → EReal), (∀ y, 0 ≤ v y) →
              erealIntegral μ v = ↑(∫⁻ y, (v y ⊔ 0).toENNReal ∂μ) := by
            intro μ v hv
            unfold erealIntegral
            have : ∀ y, (-v y ⊔ 0).toENNReal = 0 := by
              intro y
              have h1 : -v y ≤ 0 := by simpa using hv y
              simp [max_eq_right h1]
            simp [this]
          have hInn0 : ∀ (μ : Measure E) (v : E → EReal), (∀ y, 0 ≤ v y) → 0 ≤ erealIntegral μ v := by
            intro μ v hv; rw [hInn μ v hv]; exact EReal.coe_ennreal_nonneg _
          have hP0 : ∀ n (π : ℕ → E → A) x, 0 ≤ Jnpi M (fun p => max (M.r p) 0) π n x := by
            intro n
            induction n with
            | zero => intro π x; rw [hJzero]
            | succ n ih =>
              intro π x
              rw [hJsucc]
              exact add_nonneg (by exact_mod_cast le_max_right _ _) (mul_nonneg hβ0 (hInn0 _ _ (ih _)))
          have hPmono : ∀ n (π : ℕ → E → A) x, Jnpi M (fun p => max (M.r p) 0) π n x ≤
              Jnpi M (fun p => max (M.r p) 0) π (n+1) x := by
            intro n
            induction n with
            | zero => intro π x; exact hP0 1 π x
            | succ n ih =>
              intro π x
              rw [hJsucc, hJsucc _ _ (n+1)]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmono _ _ _ (ih _)) hβ0)
          have hJP : ∀ n (π : ℕ → E → A) x, Jnpi M M.r π n x ≤ Jnpi M (fun p => max (M.r p) 0) π n x := by
            intro n
            induction n with
            | zero => intro π x; rw [hJzero, hJzero]
            | succ n ih =>
              intro π x
              rw [hJsucc, hJsucc]
              exact add_le_add (by exact_mod_cast le_max_left _ _)
                (mul_le_mul_of_nonneg_left (hmono _ _ _ (ih _)) hβ0)
          have hPtend : ∀ (π : ℕ → E → A) x, Tendsto (fun n => Jnpi M (fun p => max (M.r p) 0) π n x) atTop
              (nhds (Jinfpi M (fun p => max (M.r p) 0) π x)) := by
            intro π x
            have hm : Monotone (fun n => Jnpi M (fun p => max (M.r p) 0) π n x) :=
              monotone_nat_of_le_succ fun n => hPmono n π x
            have := tendsto_atTop_iSup hm
            unfold Jinfpi
            rw [this.limsup_eq]
            exact this
          have hPle : ∀ (π : ℕ → E → A) n x, Jnpi M (fun p => max (M.r p) 0) π n x ≤
              Jinfpi M (fun p => max (M.r p) 0) π x := by
            intro π n x
            have hm : Monotone (fun n => Jnpi M (fun p => max (M.r p) 0) π n x) :=
              monotone_nat_of_le_succ fun n => hPmono n π x
            exact hm.ge_of_tendsto (hPtend π x) n
          have hPfin : ∀ (π : ℕ → E → A), IsPolicyOf M π → ∀ x,
              Jinfpi M (fun p => max (M.r p) 0) π x < ⊤ := fun π hπ x =>
            lt_of_le_of_lt (le_iSup₂ (f := fun π _ => Jinfpi M (fun p => max (M.r p) 0) π x) π hπ) (hA x)
          have hDxf : (∀ x, Dxf x = ∅) → ∀ x a, a ∈ M.Dx x → L M Jf (x, a) ≤ Jf x := by
            intro hD x a ha
            by_contra hc
            replace hc := not_le.mp hc
            have : a ∈ Dxf x := ⟨ha, hc⟩
            rw [hD x] at this
            exact this
          have hJfle : ∀ x, Jf x ≤ Jinf M x := fun x =>
            le_iSup₂ (f := fun π _ => Jinfpi M M.r π x) (fun _ => f) (fun _ => hf)
          have partB : (∀ x, Dxf x = ∅) → (∀ x, 0 ≤ Jf x) → (∀ v ∈ IB M, T M v ∈ IB M) → Jf = Jinf M := by
            intro hD hnn _
            funext x
            apply le_antisymm (hJfle x)
            apply iSup₂_le
            intro π hπ
            have key : ∀ n (π : ℕ → E → A), IsPolicyOf M π → ∀ x, Jnpi M M.r π n x ≤ Jf x := by
              intro n
              induction n with
              | zero => intro π _ x; rw [hJzero]; exact hnn x
              | succ n ih =>
                intro π hπ x
                rw [hJsucc]
                calc _ ≤ L M Jf (x, π 0 x) := add_le_add le_rfl
                        (mul_le_mul_of_nonneg_left (hmono _ _ _ (ih _ (fun k => hπ (k+1)))) hβ0)
                  _ ≤ Jf x := hDxf hD x _ ((hπ 0).2 x)
            exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => key n π hπ x)
          have hcoe : ∀ x : ℝ, ((x : EReal) ⊔ 0).toENNReal = ENNReal.ofReal (max x 0) := by
            intro x
            have : ((x : EReal) ⊔ 0) = ((max x 0 : ℝ) : EReal) := by
              rcases le_total x 0 with h | h
              · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]; rfl
              · rw [max_eq_left h, max_eq_left (by exact_mod_cast h)]
            rw [this, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
          have hpt : ∀ (t s : EReal), 0 ≤ s → s ≠ ⊤ →
              ((t+s) ⊔ 0).toENNReal + (-t ⊔ 0).toENNReal ≤
                (-(t+s) ⊔ 0).toENNReal + (t ⊔ 0).toENNReal + (s ⊔ 0).toENNReal ∧
              (t ⊔ 0).toENNReal ≤ ((t+s) ⊔ 0).toENNReal ∧
              ((t+s) ⊔ 0).toENNReal ≤ (t ⊔ 0).toENNReal + (s ⊔ 0).toENNReal ∧
              (-t ⊔ 0).toENNReal ≤ (-(t+s) ⊔ 0).toENNReal + (s ⊔ 0).toENNReal := by
            intro t s hs hst
            have hsb : s ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hs
            lift s to ℝ using ⟨hst, hsb⟩
            have hs' : (0:ℝ) ≤ s := by exact_mod_cast hs
            induction t using EReal.rec with
            | bot => simp
            | top => simp
            | coe a =>
              rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg, hcoe, hcoe, hcoe, hcoe, hcoe]
              refine ⟨?_, ?_, ?_, ?_⟩ <;>
                repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              all_goals apply ENNReal.ofReal_le_ofReal
              all_goals
                simp only [max_def] <;> split_ifs <;> linarith
          have hkey : ∀ A A' B B' W : ENNReal, W ≠ ⊤ → A' ≤ A + W → B ≤ B' + W → A ≤ A' →
              A' + B ≤ B' + A + W → (A':EReal) + -(B':EReal) ≤ (A:EReal) + -(B:EReal) + (W:EReal) := by
            intro A A' B B' W hW h1 h2 h3 h4
            by_cases hB' : B' = ⊤
            · subst hB'; simp
            have hB : B ≠ ⊤ := ne_top_of_le_ne_top (by simp [hB', hW]) h2
            by_cases hA : A = ⊤
            · subst hA
              have : ((⊤ : ENNReal) : EReal) + -(B : EReal) = ⊤ := by
                lift B to NNReal using hB
                simp
              rw [this]; simp
            have hA' : A' ≠ ⊤ := ne_top_of_le_ne_top (by simp [hA, hW]) h1
            lift A to NNReal using hA
            lift A' to NNReal using hA'
            lift B to NNReal using hB
            lift B' to NNReal using hB'
            lift W to NNReal using hW
            have h4' : (A':ℝ) + B ≤ B' + A + W := by exact_mod_cast h4
            have e : ∀ q : NNReal, ((q : ENNReal) : EReal) = ((q : ℝ) : EReal) := fun q => rfl
            rw [e, e, e, e, e, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
            exact_mod_cast (by linarith : (A':ℝ) + -B' ≤ A + -B + W)
          have hadd : ∀ (μ : Measure E) (u w : E → EReal), Measurable u → Measurable w → (∀ y, 0 ≤ w y) →
              (∀ y, w y ≠ ⊤) → erealIntegral μ w ≠ ⊤ →
              erealIntegral μ (fun y => u y + w y) ≤ erealIntegral μ u + erealIntegral μ w := by
            intro μ u w hu hw hw0 hwt hWt
            rw [hInn μ w hw0] at hWt ⊢
            have hWt' : (∫⁻ y, (w y ⊔ 0).toENNReal ∂μ) ≠ ⊤ := by
              intro h; rw [h] at hWt; exact hWt rfl
            have mup : Measurable fun y => (u y ⊔ 0).toENNReal := (hu.max measurable_const).ereal_toENNReal
            have mun : Measurable fun y => (-u y ⊔ 0).toENNReal := (hu.neg.max measurable_const).ereal_toENNReal
            have mwp : Measurable fun y => (w y ⊔ 0).toENNReal := (hw.max measurable_const).ereal_toENNReal
            unfold erealIntegral
            apply hkey _ _ _ _ _ hWt'
            · rw [← lintegral_add_right _ mwp]
              exact lintegral_mono fun y => (hpt (u y) (w y) (hw0 y) (hwt y)).2.2.1
            · rw [← lintegral_add_right _ mwp]
              exact lintegral_mono fun y => (hpt (u y) (w y) (hw0 y) (hwt y)).2.2.2
            · exact lintegral_mono fun y => (hpt (u y) (w y) (hw0 y) (hwt y)).2.1
            · rw [← lintegral_add_right _ mup, ← lintegral_add_right _ mwp]
              exact le_trans (le_lintegral_add _ _) (lintegral_mono fun y => (hpt (u y) (w y) (hw0 y) (hwt y)).1)
          have cphp : Continuous fun t : EReal => (t ⊔ 0).toENNReal :=
            EReal.continuous_toENNReal.comp (continuous_id.max continuous_const)
          have cphn : Continuous fun t : EReal => (-t ⊔ 0).toENNReal :=
            EReal.continuous_toENNReal.comp (continuous_neg.max continuous_const)
          have mphp : Monotone fun t : EReal => (t ⊔ 0).toENNReal :=
            fun a b h => EReal.toENNReal_le_toENNReal (sup_le_sup_right h 0)
          have aphn : Antitone fun t : EReal => (-t ⊔ 0).toENNReal :=
            fun a b h => EReal.toENNReal_le_toENNReal (sup_le_sup_right (EReal.neg_le_neg_iff.mpr h) 0)
          have hPiter : ∀ (π : ℕ → E → A), IsPolicyOf M π → ∀ x,
              ((max (M.r (x, π 0 x)) 0 : ℝ) : EReal) + (M.β : EReal) * erealIntegral (M.Q (x, π 0 x))
                (Jinfpi M (fun p => max (M.r p) 0) (fun k => π (k+1))) ≤
                Jinfpi M (fun p => max (M.r p) 0) π x := by
            intro π hπ x
            set μ := M.Q (x, π 0 x)
            set σ : ℕ → E → A := fun k => π (k+1)
            have hσ : IsPolicyOf M σ := fun k => hπ (k+1)
            have hInfnn : ∀ y, 0 ≤ Jinfpi M (fun p => max (M.r p) 0) σ y := fun y => le_trans (hP0 0 σ y) (hPle σ 0 y)
            have hT : Tendsto (fun m => erealIntegral μ (Jnpi M (fun p => max (M.r p) 0) σ m)) atTop
                (nhds (erealIntegral μ (Jinfpi M (fun p => max (M.r p) 0) σ))) := by
              rw [hInn μ _ hInfnn]
              simp_rw [hInn μ _ (hP0 _ σ)]
              apply (continuous_coe_ennreal_ereal.tendsto _).comp
              apply lintegral_tendsto_of_tendsto_of_monotone
              · intro m
                exact ((hmeas _ hrpm m σ hσ).max measurable_const).ereal_toENNReal.aemeasurable
              · exact Eventually.of_forall fun y => monotone_nat_of_le_succ fun m => mphp (hPmono m σ y)
              · exact Eventually.of_forall fun y => (cphp.tendsto _).comp (hPtend σ y)
            calc _ = limsup (fun _ : ℕ => ((max (M.r (x, π 0 x)) 0 : ℝ) : EReal)) atTop +
                  liminf (fun m => (M.β : EReal) * erealIntegral μ (Jnpi M (fun p => max (M.r p) 0) σ m)) atTop := by
                  rw [limsup_const, EReal.liminf_const_mul_of_nonneg_of_ne_top hβ0 (EReal.coe_ne_top _),
                    hT.liminf_eq]
              _ ≤ limsup ((fun _ : ℕ => ((max (M.r (x, π 0 x)) 0 : ℝ) : EReal)) +
                  (fun m => (M.β : EReal) * erealIntegral μ (Jnpi M (fun p => max (M.r p) 0) σ m))) atTop :=
                  EReal.le_limsup_add
              _ = limsup (fun m => Jnpi M (fun p => max (M.r p) 0) π (m + 1) x) atTop := rfl
              _ = _ := limsup_nat_add (fun m => Jnpi M (fun p => max (M.r p) 0) π m x) 1
          have hRF : ∀ (μ : Measure E) (u : ℕ → E → EReal) (g : E → EReal), (∀ m, Measurable (u m)) →
              Measurable g → (∀ m y, u m y ≤ g y) → (∫⁻ y, (g y ⊔ 0).toENNReal ∂μ) ≠ ⊤ →
              limsup (fun m => erealIntegral μ (u m)) atTop ≤
                erealIntegral μ (fun y => limsup (fun m => u m y) atTop) := by
            intro μ u g hu hg hug hG
            unfold erealIntegral
            set Am : ℕ → ENNReal := fun m => ∫⁻ y, (u m y ⊔ 0).toENNReal ∂μ
            set Bm : ℕ → ENNReal := fun m => ∫⁻ y, (-u m y ⊔ 0).toENNReal ∂μ
            have hAG : ∀ m, Am m ≤ ∫⁻ y, (g y ⊔ 0).toENNReal ∂μ := fun m =>
              lintegral_mono fun y => mphp (hug m y)
            have hlimA : limsup (fun m => (Am m : EReal)) atTop = ((limsup Am atTop : ENNReal) : EReal) :=
              ((Monotone.map_limsup_of_continuousAt (f := ((↑) : ENNReal → EReal))
                (fun a b h => EReal.coe_ennreal_le_coe_ennreal_iff.mpr h) Am
                continuous_coe_ennreal_ereal.continuousAt)).symm
            have hliminfB : liminf (fun m => (Bm m : EReal)) atTop = ((liminf Bm atTop : ENNReal) : EReal) :=
              ((Monotone.map_liminf_of_continuousAt (f := ((↑) : ENNReal → EReal))
                (fun a b h => EReal.coe_ennreal_le_coe_ennreal_iff.mpr h) Bm
                continuous_coe_ennreal_ereal.continuousAt)).symm
            have hA1 : limsup Am atTop ≤ ∫⁻ y, ((limsup (fun m => u m y) atTop) ⊔ 0).toENNReal ∂μ := by
              refine le_trans (limsup_lintegral_le (fun y => (g y ⊔ 0).toENNReal)
                (fun m => ((hu m).max measurable_const).ereal_toENNReal)
                (fun m => Eventually.of_forall fun y => mphp (hug m y)) hG) (le_of_eq ?_)
              congr 1; funext y
              exact (mphp.map_limsup_of_continuousAt (fun m => u m y) cphp.continuousAt).symm
            have hB1 : ∫⁻ y, (-(limsup (fun m => u m y) atTop) ⊔ 0).toENNReal ∂μ ≤ liminf Bm atTop := by
              refine le_trans (le_of_eq ?_) (lintegral_liminf_le
                (fun m => ((hu m).neg.max measurable_const).ereal_toENNReal))
              congr 1; funext y
              exact (aphn.map_limsup_of_continuousAt (fun m => u m y) cphn.continuousAt)
            have hAtop : limsup (fun m => (Am m : EReal)) atTop ≠ ⊤ := by
              rw [hlimA]
              intro h
              have h2 : limsup Am atTop = ⊤ := EReal.coe_ennreal_eq_top_iff.mp h
              apply hG
              rw [eq_top_iff, ← h2]
              exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hAG)
            calc limsup (fun m => (Am m : EReal) + -(Bm m : EReal)) atTop
                ≤ limsup (fun m => (Am m : EReal)) atTop + limsup (fun m => -(Bm m : EReal)) atTop :=
                  EReal.limsup_add_le (Or.inr (by
                    intro h
                    have : limsup (fun m => -(Bm m : EReal)) atTop ≤ 0 :=
                      limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun m => by
                        simpa using EReal.coe_ennreal_nonneg (Bm m))
                    rw [h] at this; exact absurd this (by simp))) (Or.inl hAtop)
              _ = ((limsup Am atTop : ENNReal) : EReal) + -((liminf Bm atTop : ENNReal) : EReal) := by
                  rw [hlimA, ← hliminfB]
                  congr 1
                  exact EReal.limsup_neg (v := fun m => (Bm m : EReal))
              _ ≤ _ := by
                  apply add_le_add
                  · exact_mod_cast hA1
                  · apply EReal.neg_le_neg_iff.mpr
                    exact_mod_cast hB1
          have hβpos : (0:ℝ) < M.β := M.hβ0
          have hfinof : ∀ (R : ℝ) (Z W : EReal), (R : EReal) + (M.β : EReal) * Z ≤ W → W < ⊤ → Z ≠ ⊤ := by
            intro R Z W h hW hZ
            rw [hZ, EReal.coe_mul_top_of_pos hβpos, EReal.coe_add_top] at h
            exact absurd (top_le_iff.mp h) (ne_of_lt hW)
          have hsubfin : ∀ a b : EReal, 0 ≤ b → b ≤ a → a < ⊤ → 0 ≤ a - b ∧ a - b ≠ ⊤ ∧ b + (a - b) = a := by
            intro a b hb hba ha
            have hb' : b ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hb
            have ha' : a ≠ ⊥ := ne_bot_of_le_ne_bot hb' hba
            have hbt : b ≠ ⊤ := ne_top_of_le_ne_top (ne_of_lt ha) hba
            lift a to ℝ using ⟨ne_of_lt ha, ha'⟩
            lift b to ℝ using ⟨hbt, hb'⟩
            have : b ≤ a := by exact_mod_cast hba
            rw [← EReal.coe_sub, ← EReal.coe_add]
            refine ⟨by exact_mod_cast (by linarith : (0:ℝ) ≤ a - b), EReal.coe_ne_top _, by congr 1; ring⟩
          have hlift : ∀ (R : ℝ) (X Y Z W : EReal), 0 ≤ X → 0 ≤ Y → X + Y ≤ Z →
              (R : EReal) + (M.β : EReal) * Z ≤ W → W < ⊤ → (M.β : EReal) * Y ≤ W - ((R : EReal) + (M.β : EReal) * X) := by
            intro R X Y Z W hX hY hXYZ hZW hW
            have hZ : Z ≠ ⊤ := hfinof R Z W hZW hW
            have hXt : X ≠ ⊤ := by
              intro h; rw [h, EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot (by simp) hY)] at hXYZ
              exact hZ (top_le_iff.mp hXYZ)
            have hYt : Y ≠ ⊤ := by
              intro h; rw [h, EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot (by simp) hX)] at hXYZ
              exact hZ (top_le_iff.mp hXYZ)
            have hXb : X ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hX
            have hYb : Y ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hY
            have hZb : Z ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) (le_trans hX (le_trans (by simpa using add_le_add (le_refl X) hY) hXYZ))
            lift X to ℝ using ⟨hXt, hXb⟩
            lift Y to ℝ using ⟨hYt, hYb⟩
            lift Z to ℝ using ⟨hZ, hZb⟩
            have hWb : W ≠ ⊥ := ne_bot_of_le_ne_bot (by rw [← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_ne_bot _) hZW
            lift W to ℝ using ⟨ne_of_lt hW, hWb⟩
            rw [← EReal.coe_mul, ← EReal.coe_add] at hZW
            rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]
            have h1 : X + Y ≤ Z := by exact_mod_cast hXYZ
            have h2 : R + M.β * Z ≤ W := by exact_mod_cast hZW
            exact_mod_cast (by nlinarith : M.β * Y ≤ W - (R + M.β * X))
          have hPinfmeas : ∀ (π : ℕ → E → A), IsPolicyOf M π →
              Measurable (Jinfpi M (fun p => max (M.r p) 0) π) := fun π hπ =>
            Measurable.limsup (fun m => hmeas _ hrpm m π hπ)
          have hJfmeas : Measurable Jf := Measurable.limsup (fun m => hmeas _ M.hr_meas m _ (fun _ => hf))
          have hβnt : (M.β : EReal) ≠ ⊤ := EReal.coe_ne_top _
          have hTf : ∀ y, Jf y ≤ L M Jf (y, f y) := by
            intro y
            set μ := M.Q (y, f y)
            have hfin : (∫⁻ z, (Jinfpi M (fun p => max (M.r p) 0) (fun _ => f) z ⊔ 0).toENNReal ∂μ) ≠ ⊤ := by
              have h1 := hPiter (fun _ => f) (fun _ => hf) y
              have h2 := hfinof _ _ _ h1 (hPfin _ (fun _ => hf) y)
              rw [hInn μ _ (fun z => le_trans (hP0 0 _ z) (hPle _ 0 z))] at h2
              intro h3; rw [h3] at h2; exact h2 rfl
            have hRF' := hRF μ (fun m => Jnpi M M.r (fun _ => f) m) (Jinfpi M (fun p => max (M.r p) 0) (fun _ => f))
              (fun m => hmeas _ M.hr_meas m _ (fun _ => hf)) (hPinfmeas _ (fun _ => hf))
              (fun m z => le_trans (hJP m _ z) (hPle _ m z)) hfin
            calc Jf y = limsup (fun m => Jnpi M M.r (fun _ => f) (m + 1) y) atTop :=
                  (limsup_nat_add (fun m => Jnpi M M.r (fun _ => f) m y) 1).symm
              _ = limsup ((fun _ : ℕ => (M.r (y, f y) : EReal)) +
                    fun m => (M.β : EReal) * erealIntegral μ (Jnpi M M.r (fun _ => f) m)) atTop := rfl
              _ ≤ limsup (fun _ : ℕ => (M.r (y, f y) : EReal)) atTop +
                    limsup (fun m => (M.β : EReal) * erealIntegral μ (Jnpi M M.r (fun _ => f) m)) atTop :=
                  EReal.limsup_add_le (Or.inl (by rw [limsup_const]; exact EReal.coe_ne_bot _))
                    (Or.inl (by rw [limsup_const]; exact EReal.coe_ne_top _))
              _ = (M.r (y, f y) : EReal) + (M.β : EReal) *
                    limsup (fun m => erealIntegral μ (Jnpi M M.r (fun _ => f) m)) atTop := by
                  rw [limsup_const, EReal.limsup_const_mul_of_nonneg_of_ne_top hβ0 hβnt]
              _ ≤ L M Jf (y, f y) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hRF' hβ0)
          have partA : ∀ E0 : Set E, MeasurableSet E0 → ∀ h : E → A, IsDecisionRuleOf M h →
                (∀ x ∈ E0, h x ∈ Dxf x) → (∀ x, x ∉ E0 → h x = f x) →
                (∀ x, Jf x ≤ Jinfpi M M.r (fun _ => h) x) ∧
                  ∀ x ∈ E0, Jf x < Jinfpi M M.r (fun _ => h) x := by
            intro E0 _ h hh hE0h hout
            have hTh : ∀ y, Jf y ≤ L M Jf (y, h y) := by
              intro y
              by_cases hy : y ∈ E0
              · exact (hE0h y hy).2.le
              · rw [hout y hy]; exact hTf y
            set σ : ℕ → ℕ → E → A := fun n k => if k < n then h else f with hσdef
            have hσpol : ∀ n, IsPolicyOf M (σ n) := by
              intro n k
              by_cases hk : k < n
              · simp only [hσdef, if_pos hk]; exact hh
              · simp only [hσdef, if_neg hk]; exact hf
            have hσtail : ∀ n, (fun k => σ (n+1) (k+1)) = σ n := by
              intro n; funext k; simp [hσdef]
            have hσ0 : ∀ n, σ (n+1) 0 = h := by intro n; simp [hσdef]
            have hσz : σ 0 = fun _ => f := by funext k; simp [hσdef]
            set e : ℕ → E → EReal := fun n y => Jinfpi M (fun p => max (M.r p) 0) (σ n) y -
              Jnpi M (fun p => max (M.r p) 0) (σ n) n y with hedef
            have hefacts : ∀ n y, 0 ≤ e n y ∧ e n y ≠ ⊤ ∧
                Jnpi M (fun p => max (M.r p) 0) (σ n) n y + e n y = Jinfpi M (fun p => max (M.r p) 0) (σ n) y :=
              fun n y => hsubfin _ _ (hP0 _ _ _) (hPle _ _ _) (hPfin _ (hσpol n) y)
            have hemeas : ∀ n, Measurable (e n) := by
              intro n
              have : e n = fun y => Jinfpi M (fun p => max (M.r p) 0) (σ n) y +
                  -Jnpi M (fun p => max (M.r p) 0) (σ n) n y := by
                funext y; simp only [hedef, sub_eq_add_neg]
              rw [this]
              exact Measurable.add (hPinfmeas _ (hσpol n)) (hmeas _ hrpm n _ (hσpol n)).neg
            have hestep : ∀ n x, (M.β : EReal) * erealIntegral (M.Q (x, h x)) (e n) ≤ e (n+1) x := by
              intro n x
              have h1 := hPiter (σ (n+1)) (hσpol _) x
              rw [hσtail, hσ0] at h1
              have h2 : Jnpi M (fun p => max (M.r p) 0) (σ (n+1)) (n+1) x =
                  ((max (M.r (x, h x)) 0 : ℝ) : EReal) + (M.β : EReal) *
                    erealIntegral (M.Q (x, h x)) (Jnpi M (fun p => max (M.r p) 0) (σ n) n) := by
                rw [hJsucc, hσtail, hσ0]
              have hsup : erealIntegral (M.Q (x, h x)) (Jnpi M (fun p => max (M.r p) 0) (σ n) n) +
                  erealIntegral (M.Q (x, h x)) (e n) ≤
                  erealIntegral (M.Q (x, h x)) (Jinfpi M (fun p => max (M.r p) 0) (σ n)) := by
                rw [hInn _ _ (hP0 _ _), hInn _ _ (fun y => (hefacts n y).1),
                  hInn _ _ (fun y => le_trans (hP0 0 _ y) (hPle _ 0 y)), ← EReal.coe_ennreal_add]
                apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
                refine le_trans (le_lintegral_add _ _) (le_of_eq ?_)
                congr 1; funext y
                rw [← (hefacts n y).2.2, max_eq_left (hP0 _ _ _), max_eq_left (hefacts n y).1,
                  max_eq_left (add_nonneg (hP0 _ _ _) (hefacts n y).1),
                  EReal.toENNReal_add (hP0 _ _ _) (hefacts n y).1]
              show _ ≤ Jinfpi M (fun p => max (M.r p) 0) (σ (n+1)) x -
                Jnpi M (fun p => max (M.r p) 0) (σ (n+1)) (n+1) x
              rw [h2]
              exact hlift _ _ _ _ _ (hInn0 _ _ (hP0 _ _)) (hInn0 _ _ (fun y => (hefacts n y).1)) hsup h1
                (hPfin _ (hσpol _) x)
            have hstep : ∀ n x, (∀ y, Jf y ≤ Jnpi M M.r (fun _ => h) n y + e n y) →
                L M Jf (x, h x) ≤ Jnpi M M.r (fun _ => h) (n+1) x + e (n+1) x := by
              intro n x hn
              have hIe : erealIntegral (M.Q (x, h x)) (e n) ≠ ⊤ := by
                intro ht
                have := hestep n x
                rw [ht, EReal.coe_mul_top_of_pos hβpos] at this
                exact (hefacts (n+1) x).2.1 (top_le_iff.mp this)
              have hadd' := hadd (M.Q (x, h x)) (Jnpi M M.r (fun _ => h) n) (e n)
                (hmeas _ M.hr_meas n _ (fun _ => hh)) (hemeas n) (fun y => (hefacts n y).1)
                (fun y => (hefacts n y).2.1) hIe
              calc L M Jf (x, h x) ≤ (M.r (x, h x) : EReal) + (M.β : EReal) *
                    erealIntegral (M.Q (x, h x)) (fun y => Jnpi M M.r (fun _ => h) n y + e n y) :=
                    add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmono _ _ _ hn) hβ0)
                _ ≤ (M.r (x, h x) : EReal) + (M.β : EReal) *
                    (erealIntegral (M.Q (x, h x)) (Jnpi M M.r (fun _ => h) n) +
                      erealIntegral (M.Q (x, h x)) (e n)) :=
                    add_le_add le_rfl (mul_le_mul_of_nonneg_left hadd' hβ0)
                _ = Jnpi M M.r (fun _ => h) (n+1) x + (M.β : EReal) * erealIntegral (M.Q (x, h x)) (e n) := by
                    rw [EReal.left_distrib_of_nonneg_of_ne_top hβ0 hβnt, ← add_assoc, hJsucc]
                _ ≤ _ := add_le_add le_rfl (hestep n x)
            have hmain : ∀ n y, Jf y ≤ Jnpi M M.r (fun _ => h) n y + e n y := by
              intro n
              induction n with
              | zero =>
                intro y
                have : e 0 y = Jinfpi M (fun p => max (M.r p) 0) (fun _ => f) y := by
                  simp only [hedef, hσz, hJzero, sub_zero]
                rw [hJzero, this, zero_add]
                exact limsup_le_limsup (Eventually.of_forall fun m => hJP m _ y)
              | succ n ih => intro y; exact (hTh y).trans (hstep n y ih)
            have hLJh : ∀ x, L M Jf (x, h x) ≤ Jinfpi M M.r (fun _ => h) x := by
              intro x
              set c : ℕ → EReal := fun n => ⨆ π ∈ {π : ℕ → E → A | IsPolicyOf M π},
                (Jinfpi M (fun p => max (M.r p) 0) π x - Jnpi M (fun p => max (M.r p) 0) π n x) with hcdef
              have hc : Tendsto (fun n => c (n+1)) atTop (nhds 0) := (hC x).comp (tendsto_add_atTop_nat 1)
              have hle : ∀ n, L M Jf (x, h x) ≤ Jnpi M M.r (fun _ => h) (n+1) x + c (n+1) := by
                intro n
                refine le_trans (hstep n x (hmain n)) (add_le_add le_rfl ?_)
                exact le_iSup₂ (f := fun π (_ : π ∈ {π : ℕ → E → A | IsPolicyOf M π}) =>
                  Jinfpi M (fun p => max (M.r p) 0) π x - Jnpi M (fun p => max (M.r p) 0) π (n+1) x)
                  (σ (n+1)) (hσpol (n+1))
              calc L M Jf (x, h x) ≤ limsup ((fun n => Jnpi M M.r (fun _ => h) (n+1) x) +
                    fun n => c (n+1)) atTop :=
                    le_limsup_of_frequently_le (Frequently.of_forall hle) (by isBoundedDefault)
                _ ≤ limsup (fun n => Jnpi M M.r (fun _ => h) (n+1) x) atTop + limsup (fun n => c (n+1)) atTop :=
                    EReal.limsup_add_le (Or.inr (by rw [hc.limsup_eq]; simp))
                      (Or.inr (by rw [hc.limsup_eq]; simp))
                _ = Jinfpi M M.r (fun _ => h) x := by
                    rw [hc.limsup_eq, add_zero]
                    exact limsup_nat_add (fun m => Jnpi M M.r (fun _ => h) m x) 1
            exact ⟨fun x => (hTh x).trans (hLJh x), fun x hx => (hE0h x hx).2.trans_le (hLJh x)⟩
          have partC : ∀ (b : E → ℝ) (cr αb : ℝ), IsBoundingFunction M b cr αb → M.β * αb < 1 →
                (∀ v ∈ IBb b, ∃ w ∈ IBb b, T M (fun y => (v y : EReal)) = fun y => (w y : EReal)) →
                (∀ x, Dxf x = ∅) → Jf = Jinf M := by
            intro b cr αb hb hβα _ hD
            have hα0 : 0 ≤ M.β * αb := mul_nonneg M.hβ0.le hb.hαb
            set K : ℝ := cr / (1 - M.β * αb) with hKdef
            have hK0 : 0 ≤ K := div_nonneg hb.hcr (by linarith)
            have hKeq : cr + M.β * αb * K = K := by
              have hne : 1 - M.β * αb ≠ 0 := by linarith
              have : K * (1 - M.β * αb) = cr := div_mul_cancel₀ _ hne
              linear_combination -this
            have hlb : ∀ c : ℝ, 0 ≤ c → ∀ x a, (x, a) ∈ M.D →
                ∫⁻ y, ENNReal.ofReal (c * b y) ∂(M.Q (x, a)) ≤ ENNReal.ofReal (c * αb * b x) := by
              intro c hc x a hxa
              simp_rw [ENNReal.ofReal_mul hc]
              rw [lintegral_const_mul _ hb.hb_meas.ennreal_ofReal, mul_assoc, ENNReal.ofReal_mul hc]
              gcongr; exact hb.hQ _ hxa
            have hIup : ∀ c : ℝ, 0 ≤ c → ∀ x a, (x, a) ∈ M.D →
                erealIntegral (M.Q (x, a)) (fun y => ((c * b y : ℝ) : EReal)) ≤ ((c * αb * b x : ℝ) : EReal) := by
              intro c hc x a hxa
              rw [hInn _ _ (fun y => by exact_mod_cast mul_nonneg hc (hb.hb_nonneg y))]
              simp_rw [hcoe, max_eq_left (mul_nonneg hc (hb.hb_nonneg _))]
              calc ((∫⁻ y, ENNReal.ofReal (c * b y) ∂(M.Q (x, a)) : ENNReal) : EReal)
                  ≤ ((ENNReal.ofReal (c * αb * b x) : ENNReal) : EReal) :=
                    EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hlb c hc x a hxa)
                _ = ((c * αb * b x : ℝ) : EReal) := by
                    rw [EReal.coe_ennreal_ofReal, max_eq_left
                      (mul_nonneg (mul_nonneg hc hb.hαb) (hb.hb_nonneg x))]
            have hIlo : ∀ c : ℝ, 0 ≤ c → ∀ x a, (x, a) ∈ M.D →
                ((-(c * αb * b x) : ℝ) : EReal) ≤
                  erealIntegral (M.Q (x, a)) (fun y => ((-(c * b y) : ℝ) : EReal)) := by
              intro c hc x a hxa
              unfold erealIntegral
              have e1 : ∀ y, (((-(c * b y) : ℝ) : EReal) ⊔ 0).toENNReal = 0 := by
                intro y; rw [hcoe, max_eq_right (by nlinarith [hb.hb_nonneg y])]; simp
              have e2 : ∀ y, (-((-(c * b y) : ℝ) : EReal) ⊔ 0).toENNReal = ENNReal.ofReal (c * b y) := by
                intro y; rw [← EReal.coe_neg, neg_neg, hcoe, max_eq_left (mul_nonneg hc (hb.hb_nonneg y))]
              simp_rw [e1, e2]
              simp only [lintegral_zero, EReal.coe_ennreal_zero, zero_add]
              rw [EReal.coe_neg]
              apply EReal.neg_le_neg_iff.mpr
              calc ((∫⁻ y, ENNReal.ofReal (c * b y) ∂(M.Q (x, a)) : ENNReal) : EReal)
                  ≤ ((ENNReal.ofReal (c * αb * b x) : ENNReal) : EReal) :=
                    EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hlb c hc x a hxa)
                _ = ((c * αb * b x : ℝ) : EReal) := by
                    rw [EReal.coe_ennreal_ofReal, max_eq_left
                      (mul_nonneg (mul_nonneg hc hb.hαb) (hb.hb_nonneg x))]
            have hJlo : ∀ m y, ((-(K * b y) : ℝ) : EReal) ≤ Jnpi M M.r (fun _ => f) m y := by
              intro m
              induction m with
              | zero => intro y; rw [hJzero]; show _ ≤ ((0:ℝ):EReal); exact_mod_cast (by nlinarith [hb.hb_nonneg y] : -(K * b y) ≤ 0)
              | succ m ih =>
                intro y
                rw [hJsucc]
                have hr : -(cr * b y) ≤ M.r (y, f y) := by
                  have := hb.hr _ (hf.2 y); exact le_trans (neg_le_neg this) (neg_abs_le _)
                calc ((-(K * b y) : ℝ) : EReal) = ((-(cr * b y) : ℝ) : EReal) + (M.β : EReal) *
                      ((-(K * αb * b y) : ℝ) : EReal) := by
                      rw [← EReal.coe_mul, ← EReal.coe_add]; congr 1
                      have : K * b y = (cr + M.β * αb * K) * b y := by rw [hKeq]
                      rw [this]; ring
                  _ ≤ _ := add_le_add (by exact_mod_cast hr) (mul_le_mul_of_nonneg_left
                      (le_trans (hIlo K hK0 y (f y) (hf.2 y)) (hmono _ _ _ ih)) hβ0)
            have hJflo : ∀ y, ((-(K * b y) : ℝ) : EReal) ≤ Jf y := fun y =>
              le_limsup_of_frequently_le (Frequently.of_forall fun m => hJlo m y) (by isBoundedDefault)
            have hclaim : ∀ n (π : ℕ → E → A), IsPolicyOf M π → ∀ y,
                Jnpi M M.r π n y ≤ Jf y + (((M.β * αb) ^ n * (2 * K) * b y : ℝ) : EReal) := by
              intro n
              induction n with
              | zero =>
                intro π _ y
                rw [hJzero]
                calc (0 : EReal) ≤ ((-(K * b y) : ℝ) : EReal) + (((M.β * αb) ^ 0 * (2 * K) * b y : ℝ) : EReal) := by
                      rw [← EReal.coe_add]
                      exact_mod_cast (by nlinarith [hb.hb_nonneg y] : (0:ℝ) ≤ -(K * b y) + (M.β * αb) ^ 0 * (2 * K) * b y)
                  _ ≤ _ := add_le_add (hJflo y) le_rfl
              | succ n ih =>
                intro π hπ y
                set cn : ℝ := (M.β * αb) ^ n * (2 * K)
                have hcn : 0 ≤ cn := mul_nonneg (pow_nonneg hα0 n) (by linarith)
                have hxa : (y, π 0 y) ∈ M.D := (hπ 0).2 y
                have hwm : Measurable fun z => ((cn * b z : ℝ) : EReal) :=
                  (measurable_const.mul hb.hb_meas).coe_real_ereal
                have hIw := hIup cn hcn y (π 0 y) hxa
                have hadd' := hadd (M.Q (y, π 0 y)) Jf (fun z => ((cn * b z : ℝ) : EReal)) hJfmeas hwm
                  (fun z => by exact_mod_cast mul_nonneg hcn (hb.hb_nonneg z)) (fun z => EReal.coe_ne_top _)
                  (ne_top_of_le_ne_top (EReal.coe_ne_top _) hIw)
                rw [hJsucc]
                calc _ ≤ (M.r (y, π 0 y) : EReal) + (M.β : EReal) *
                      erealIntegral (M.Q (y, π 0 y)) (fun z => Jf z + ((cn * b z : ℝ) : EReal)) :=
                      add_le_add le_rfl (mul_le_mul_of_nonneg_left
                        (hmono _ _ _ (ih _ (fun k => hπ (k+1)))) hβ0)
                  _ ≤ (M.r (y, π 0 y) : EReal) + (M.β : EReal) *
                      (erealIntegral (M.Q (y, π 0 y)) Jf +
                        erealIntegral (M.Q (y, π 0 y)) (fun z => ((cn * b z : ℝ) : EReal))) :=
                      add_le_add le_rfl (mul_le_mul_of_nonneg_left hadd' hβ0)
                  _ = L M Jf (y, π 0 y) + (M.β : EReal) *
                        erealIntegral (M.Q (y, π 0 y)) (fun z => ((cn * b z : ℝ) : EReal)) := by
                      rw [EReal.left_distrib_of_nonneg_of_ne_top hβ0 hβnt, ← add_assoc]; rfl
                  _ ≤ Jf y + (M.β : EReal) * ((cn * αb * b y : ℝ) : EReal) :=
                      add_le_add (hDxf hD y _ hxa) (mul_le_mul_of_nonneg_left hIw hβ0)
                  _ = _ := by
                      rw [← EReal.coe_mul]; congr 2; simp only [cn]; ring
            funext x
            apply le_antisymm (hJfle x)
            apply iSup₂_le
            intro π hπ
            have hs : Tendsto (fun n => ((((M.β * αb) ^ n * (2 * K) * b x : ℝ)) : EReal)) atTop (nhds 0) := by
              have : Tendsto (fun n => (M.β * αb) ^ n * (2 * K) * b x) atTop (nhds 0) := by
                simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hβα).mul_const (2 * K)).mul_const (b x)
              have h2 := (continuous_coe_real_ereal.tendsto 0).comp this
              rw [EReal.coe_zero] at h2; exact h2
            calc Jinfpi M M.r π x ≤ limsup ((fun _ : ℕ => Jf x) +
                  fun n => ((((M.β * αb) ^ n * (2 * K) * b x : ℝ)) : EReal)) atTop :=
                  limsup_le_limsup (Eventually.of_forall fun n => hclaim n π hπ x)
              _ ≤ limsup (fun _ : ℕ => Jf x) atTop +
                    limsup (fun n => ((((M.β * αb) ^ n * (2 * K) * b x : ℝ)) : EReal)) atTop :=
                  EReal.limsup_add_le (Or.inr (by rw [hs.limsup_eq]; simp)) (Or.inr (by rw [hs.limsup_eq]; simp))
              _ = Jf x := by rw [hs.limsup_eq, limsup_const, add_zero]
          exact ⟨partA, partB, partC⟩
