-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_2_emission_curve_continuous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:03:26.095023+00:00
-- url     : https://prove2.me/submissions/1914fc59-64fe-493e-939f-0801400b35da

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence
import Theorems.hex_34.hex_08.Thm_CarbonPricingTraffic_section_3_1_wardrop_closed_graph
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs
import Theorems.hex_14.hex_c9.Thm_CarbonPricingTraffic_equilibrium_edge_loads_unique_general

namespace CarbonPricingTraffic.Aux

open Inst

lemma feasible_closed (N : Inst) : IsClosed N.feasible := by
  have h1 : IsClosed {x : N.Flow | ∀ ip, 0 ≤ x ip} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ip => isClosed_le continuous_const (continuous_apply ip)
  have h2 : IsClosed {x : N.Flow | ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun p _ => continuous_apply _) continuous_const
  exact h1.inter h2

lemma feasible_le (N : Inst) {x : N.Flow} (hx : x ∈ N.feasible) (ip : N.Path) :
    x ip ≤ N.d ip.1 := by
  obtain ⟨i, p⟩ := ip
  rw [← hx.2 i]
  exact Finset.single_le_sum (f := fun q : N.P i => x ⟨i, q⟩) (fun q _ => hx.1 ⟨i, q⟩)
    (Finset.mem_univ p)

lemma feasible_compact (N : Inst) : IsCompact N.feasible := by
  refine (isCompact_Icc (a := (0 : N.Flow)) (b := fun ip => N.d ip.1)).of_isClosed_subset
    (feasible_closed N) fun x hx => ⟨fun ip => hx.1 ip, fun ip => feasible_le N hx ip⟩

lemma feasible_nonempty (N : Inst) : N.feasible.Nonempty := by
  classical
  let p0 : ∀ i, N.P i := fun i => Classical.arbitrary _
  refine ⟨fun ip => if ip.2 = p0 ip.1 then N.d ip.1 else 0, fun ip => ?_, fun i => ?_⟩
  · dsimp only; split_ifs
    · exact (N.d_pos _).le
    · exact le_refl _
  · simp

lemma feasible_convex (N : Inst) : Convex ℝ N.feasible := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun ip => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 ip)) (mul_nonneg hb (hy.1 ip))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2 i, hy.2 i]
    rw [← add_mul, hab, one_mul]

/-- linear functionals are continuous -/
lemma continuous_lin {N : Inst} (c : N.Flow) : Continuous fun x : N.Flow => ∑ ip, c ip * x ip :=
  continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)

/-- a pairing of converging sequences converges -/
lemma tendsto_pair {κ : Type} [Fintype κ] {c x : ℕ → κ → ℝ} {c₀ x₀ : κ → ℝ}
    (hc : Filter.Tendsto c Filter.atTop (nhds c₀)) (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => ∑ ip, c n ip * x n ip) Filter.atTop (nhds (∑ ip, c₀ ip * x₀ ip)) :=
  tendsto_finsetSum _ fun ip _ =>
    ((continuous_apply ip).tendsto _ |>.comp hc).mul ((continuous_apply ip).tendsto _ |>.comp hx)

/-- composition with a function continuous on `F` -/
lemma tendsto_on {N : Inst} {f : N.Flow → N.Flow} (hf : ContinuousOn f N.feasible)
    {x : ℕ → N.Flow} {x₀ : N.Flow} (hxF : ∀ n, x n ∈ N.feasible) (hx₀ : x₀ ∈ N.feasible)
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀)) :=
  (hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, Filter.Eventually.of_forall hxF⟩)

end CarbonPricingTraffic.Aux

open CarbonPricingTraffic CarbonPricingTraffic.Aux in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t : E → ℝ → ℝ)
    (hcont : ∀ e, Continuous (t e)) (hmono : ∀ e, StrictMono (t e)) (ge : E → ℝ) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    ∃ Γ Θ : ℝ → ℝ, Continuous Γ ∧ Continuous Θ ∧ AntitoneOn Γ (Set.Ici 0) ∧
      ∀ l : ℝ, (N.WE1 τ g0 l).Nonempty ∧
        ∀ x ∈ N.WE1 τ g0 l, N.G1 g0 x = Γ l ∧ ∑ ip, τ x ip * x ip = Θ l := by
  intro load τ g0
  classical
  have hexch : ∀ (f : E → ℝ) (w : N.Flow),
      ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), f e) * w ip = ∑ e, f e * load w e := by
    intro f w
    simp only [Finset.sum_mul, Finset.sum_filter, load]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ip _ => ?_
    split_ifs <;> simp
  have hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
    intro x _ y _
    have hτw : ∀ z w : N.Flow, ∑ ip, τ z ip * w ip = ∑ e, t e (load z e) * load w e :=
      fun z w => hexch (fun e => t e (load z e)) w
    have e1 : ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) =
        ∑ e, (t e (load x e) - t e (load y e)) * (load x e - load y e) := by
      have : ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) =
          (∑ ip, τ x ip * x ip - ∑ ip, τ x ip * y ip) - (∑ ip, τ y ip * x ip - ∑ ip, τ y ip * y ip) := by
        simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
      rw [this, hτw, hτw, hτw, hτw]
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    rw [e1]
    refine Finset.sum_nonneg fun e _ => ?_
    rcases lt_trichotomy (load x e) (load y e) with h | h | h
    · have := hmono e h; nlinarith
    · rw [h]; ring_nf; exact le_rfl
    · have := hmono e h; nlinarith
  have hτc : Continuous τ := by
    refine continuous_pi fun ip => ?_
    refine continuous_finset_sum _ fun e _ => (hcont e).comp ?_
    exact continuous_finset_sum _ fun k _ => continuous_apply k
  have hex : ∀ l : ℝ, (N.WE1 τ g0 l).Nonempty := by
    intro l
    have hc : ContinuousOn (Inst.pricedCost τ (N.single g0) (fun _ => l)) N.feasible := by
      apply Continuous.continuousOn
      refine continuous_pi fun ip => ?_
      show Continuous fun a => τ a ip + ∑ j : Unit, l * N.single g0 j a ip
      exact ((continuous_apply ip).comp hτc).add (continuous_finset_sum _ fun j _ =>
        (show Continuous fun _ : N.Flow => l * g0 ip from continuous_const))
    obtain ⟨x, -, -, hW⟩ := lemma_3_1_wardrop_existence N _ hc
    exact ⟨x, hW⟩
  choose X hX using hex
  have huniq := equilibrium_edge_loads_unique_general N uses t hmono ge
  let Gf : N.Flow → ℝ := fun x => N.G1 g0 x
  let Tf : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
  have hGc : Continuous Gf := continuous_lin g0
  have hTc : Continuous Tf := continuous_finset_sum _ fun ip _ =>
    ((continuous_apply ip).comp hτc).mul (continuous_apply ip)
  have hgc : ∀ j : Unit, ContinuousOn (N.single g0 j) N.feasible := fun j =>
    show ContinuousOn (fun _ : N.Flow => fun ip => g0 ip) N.feasible from continuousOn_const
  -- continuity of a functional evaluated along the selection
  have hcurve : ∀ F : N.Flow → ℝ, Continuous F →
      (∀ l, ∀ x ∈ N.WE1 τ g0 l, F x = F (X l)) → Continuous fun l => F (X l) := by
    intro F hF hFu
    rw [continuous_iff_seqContinuous]
    intro ls l0 hls
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨a, ha, φ, hφ, hlim⟩ :=
      (feasible_compact N).tendsto_subseq (x := fun n => X (ls (ns n))) (fun n => (hX _).1)
    refine ⟨φ, ?_⟩
    have hl' : Filter.Tendsto (fun n => ls (ns (φ n))) Filter.atTop (nhds l0) :=
      hls.comp (hns.comp hφ.tendsto_atTop)
    have hl'' : Filter.Tendsto (fun n => fun (_ : Unit) => ls (ns (φ n))) Filter.atTop
        (nhds fun (_ : Unit) => l0) := tendsto_pi_nhds.2 fun _ => hl'
    have ha' : a ∈ N.WE1 τ g0 l0 :=
      section_3_1_wardrop_closed_graph N τ hτc.continuousOn (N.single g0) hgc
        (fun n => fun (_ : Unit) => ls (ns (φ n))) (fun n => X (ls (ns (φ n)))) (fun _ => l0) a
        hl'' hlim (fun n => hX _)
    have ht := (hF.tendsto a).comp hlim
    rw [hFu l0 a ha'] at ht
    exact ht
  have hGu : ∀ l, ∀ x ∈ N.WE1 τ g0 l, Gf x = Gf (X l) := fun l x hx =>
    (huniq l x hx (X l) (hX l)).2.1
  have hTu : ∀ l, ∀ x ∈ N.WE1 τ g0 l, Tf x = Tf (X l) := fun l x hx =>
    (huniq l x hx (X l) (hX l)).2.2
  refine ⟨fun l => Gf (X l), fun l => Tf (X l), hcurve Gf hGc hGu, hcurve Tf hTc hTu, ?_,
    fun l => ⟨⟨X l, hX l⟩, fun x hx => ⟨hGu l x hx, hTu l x hx⟩⟩⟩
  intro l₁ _ l₂ _ hle
  rcases hle.lt_or_eq with hlt | heq
  · exact (lemma_4_1_monotone_costs N τ hmon (fun (_ : Unit) => g0) (fun _ => l₁) (fun _ => l₂)
      (X l₁) (X l₂) (hX l₁) (hX l₂)).2.2 () (fun k hk => absurd rfl hk) hlt
  · rw [heq]
