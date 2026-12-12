-- Prove2me | solution 1 for ExPostPrivacy.compensated_filter
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:40:22.141203+00:00
-- url     : https://prove2.me/submissions/e8c276f8-5178-4358-8cff-f2aa49134b21
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_de.hex_cb.Thm_ExPostPrivacy_masked_domination
import Theorems.hex_cc.hex_e6.Thm_ExPostPrivacy_masked_renyi
import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal
open ExPostPrivacy

theorem solution {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (d : Rate R Y) (g : Gate R Y) (ρ δ : ℝ) (hr : 0 ≤ ρ) (hd : 0 ≤ δ)
    (hm : ∀ n, MeasurableSet {w | g n w})
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (hq : ∀ n w, allowed g n w → quote d n w ≤ δ)
    (hs : ∀ x x', adj x x' → ∃ H : Process X R Y, ∀ n w, allowed g n w →
      let h := context n w
      let M := (P.rule n h).law
      let L := (H.rule n h).law
      let e := c.val n h
      (∃ v : ℝ, Good (M x) (M x') (L x) (L x') v (d.val n h) ∧
        (∀ y, e y = v) ∧ paid c n w + v ≤ ρ) ∨
      (d.val n h = 0 ∧ ∀ U V : Measure Y,
        ((U = M x ∧ V = M x') ∨ (U = M x' ∧ V = M x)) →
        U ≪ V ∧ (∀ᵐ y ∂U, paid c n w + e y ≤ ρ) ∧
        ∀ r : ℝ, 0 < r → (∫⁻ y, (U.rnDeriv V y)^r *
          ENNReal.ofReal (Real.exp (-(r*(r+1)*e y))) ∂U) ≤ 1)) :
    let M := output P A g
    (∀ x, IsProbabilityMeasure (M x)) ∧
    (δ ≤ 1 → ∀ x x', adj x x' → Approx (M x) (M x') ρ δ) := by
  classical
  have hmask : Measurable (mask g) := by
    apply measurable_pi_lambda
    intro n
    have hset : MeasurableSet {w | allowed g n w} := by
      simp only [allowed, Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hm i
    exact Measurable.ite hset (measurable_inl.comp (measurable_pi_apply n)) measurable_const
  have hprob (R' : Process X R Y) (x : X) : IsProbabilityMeasure (output R' A g x) := by
    have : IsProbabilityMeasure (interLaw R' A x) := by unfold interLaw; infer_instance
    exact Measure.isProbabilityMeasure_map hmask.aemeasurable
  refine ⟨hprob P,?_⟩
  intro hd' x x' ha
  obtain ⟨H,hH⟩ := hs x x' ha
  let K : Process X R Y := {
    rule := fun n h => if d.val n h = 0 then P.rule n h else H.rule n h
    measurable_law := by
      intro n i
      simp only [apply_ite (fun m : Mechanism X Y => m.law i)]
      exact Measurable.ite (measurableSet_eq_fun (d.meas n) measurable_const)
        (P.measurable_law n i) (H.measurable_law n i)
  }
  have local_eq (i : X) (n : ℕ) (h : Hist R Y n × R)
      (hdom : ENNReal.ofReal (1-d.val n h) • (H.rule n h).law i ≤ (P.rule n h).law i) :
      (K.rule n h).law i = (H.rule n h).law i := by
    by_cases hz : d.val n h = 0
    · simp [hz] at hdom
      have := (P.rule n h).isProb i
      have := (H.rule n h).isProb i
      simpa [K,hz] using (Measure.eq_of_le_of_isProbabilityMeasure hdom).symm
    · simp [K,hz]
  have dom (i : X) (hi : i = x ∨ i = x') :
      ENNReal.ofReal (1-δ) • output K A g i ≤ output P A g i := by
    apply masked_domination P K A i d g δ hd hd' hm hp hq
    intro n w hw
    dsimp only
    rcases hH n w hw with ⟨v,hv,_,_⟩ | ⟨hz,_⟩
    · have he : ENNReal.ofReal (1-d.val n (context n w)) •
          (H.rule n (context n w)).law i ≤ (P.rule n (context n w)).law i := by
        rcases hi with rfl | rfl
        · exact hv.2.2.1
        · exact hv.2.2.2.1
      rw [local_eq _ _ _ he]
      exact he
    · simp [K,hz]
  refine ⟨_,_,hprob K x,hprob K x',hd,hd',dom x (Or.inl rfl),dom x' (Or.inr rfl),?_⟩
  intro a ha'
  have one (i j : X) (hij : (i=x ∧ j=x') ∨ (i=x' ∧ j=x)) :
      ZCDPtoGDP.Sharp.renyiDiv a (output K A g i) (output K A g j) ≤ ((ρ*a : ℝ) : EReal) := by
    apply masked_renyi K A i j c g ρ a hr ha' hm hp
    intro n w hw
    dsimp only
    rcases hH n w hw with ⟨v,hv,hc,ht⟩ | ⟨hz,hb⟩
    · refine Or.inl ⟨v,?_,hc,ht⟩
      have hx := local_eq x n _ hv.2.2.1
      have hy := local_eq x' n _ hv.2.2.2.1
      have hpz := hv.2.2.2.2 a ha'
      rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [hx,hy]
        exact hpz.1
      · rw [hy,hx]
        exact hpz.2
    · apply Or.inr
      have h := hb ((K.rule n (context n w)).law i) ((K.rule n (context n w)).law j) (by
        rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [K,hz])
      exact ⟨h.1,h.2.1,h.2.2 _ (sub_pos.mpr ha')⟩
  exact ⟨one x x' (Or.inl ⟨rfl,rfl⟩),one x' x (Or.inr ⟨rfl,rfl⟩)⟩
