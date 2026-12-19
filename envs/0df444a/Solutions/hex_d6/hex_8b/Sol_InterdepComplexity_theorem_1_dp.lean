-- Prove2me | solution 1 for InterdepComplexity.theorem_1_dp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:34:00.858216+00:00
-- url     : https://prove2.me/submissions/c216982c-fed0-46dd-9fd1-a25eff4f3a7e

import Mathlib
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents

namespace InterdepComplexity.DP1

open InterdepComplexity

lemma trans_last {k : ℕ} {σ : SignalOrders 2 k} {c b : Profile 2 k}
    (h : Relation.TransGen (arc σ) c b) (hcb : c ≠ b) :
    ∃ a, arc σ a b ∧ a ≠ b ∧ Relation.ReflTransGen (arc σ) c a := by
  induction h with
  | single h => exact ⟨c, h, hcb, Relation.ReflTransGen.refl⟩
  | @tail x y h1 h2 ih =>
    by_cases hx : x = y
    · subst hx; exact ih hcb
    · exact ⟨x, h2, hx, h1.to_reflTransGen⟩

lemma S_sub {k : ℕ} {σ : SignalOrders 2 k} {a b : Profile 2 k} (h : arc σ a b) (hab : a ≠ b) :
    {c | c = a ∨ Prec σ c a} ⊆ {c | c = b ∨ Prec σ c b} := by
  intro c hc
  by_cases hcb : c = b
  · exact Or.inl hcb
  right
  rcases hc with rfl | ⟨hc, _⟩
  · exact ⟨Relation.TransGen.single h, hab⟩
  · exact ⟨hc.tail h, hcb⟩

lemma S_dec {k : ℕ} {σ : SignalOrders 2 k} {b c : Profile 2 k} (hc : c = b ∨ Prec σ c b) :
    c = b ∨ ∃ a, arc σ a b ∧ a ≠ b ∧ (c = a ∨ Prec σ c a) := by
  rcases hc with rfl | ⟨hc, hcb⟩
  · exact Or.inl rfl
  right
  obtain ⟨a, h1, h2, h3⟩ := trans_last hc hcb
  refine ⟨a, h1, h2, ?_⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h3 with h | h
  · exact Or.inl h.symm
  · by_cases hca : c = a
    · exact Or.inl hca
    · exact Or.inr ⟨h, hca⟩

lemma part1 {k : ℕ} (σ : SignalOrders 2 k) (g : Profile 2 k → ℝ) (b : Profile 2 k) :
    sInf (g '' {a | a = b ∨ Prec σ a b}) =
      sInf ({g b} ∪ {d | ∃ a, arc σ a b ∧ a ≠ b ∧
        d = sInf (g '' {c | c = a ∨ Prec σ c a})}) := by
  have fin : ∀ x : Profile 2 k, (g '' {c | c = x ∨ Prec σ c x}).Finite := fun x => Set.toFinite _
  have ne : ∀ x : Profile 2 k, (g '' {c | c = x ∨ Prec σ c x}).Nonempty :=
    fun x => ⟨g x, x, Or.inl rfl, rfl⟩
  set T := ({g b} ∪ {d | ∃ a, arc σ a b ∧ a ≠ b ∧
        d = sInf (g '' {c | c = a ∨ Prec σ c a})} : Set ℝ) with hT
  have Tfin : T.Finite := by
    apply Set.Finite.union (Set.finite_singleton _)
    have : {d | ∃ a, arc σ a b ∧ a ≠ b ∧ d = sInf (g '' {c | c = a ∨ Prec σ c a})} ⊆
        Set.range (fun a : Profile 2 k => sInf (g '' {c | c = a ∨ Prec σ c a})) := by
      rintro d ⟨a, -, -, rfl⟩; exact ⟨a, rfl⟩
    exact (Set.finite_range _).subset this
  apply le_antisymm
  · apply le_csInf ⟨g b, Or.inl rfl⟩
    rintro d (hd | ⟨a, h1, h2, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hd]
      exact csInf_le (fin b).bddBelow ⟨b, Or.inl rfl, rfl⟩
    · exact csInf_le_csInf (fin b).bddBelow (ne a) (Set.image_mono (S_sub h1 h2))
  · obtain ⟨c, hc, he⟩ := (ne b).csInf_mem (fin b)
    rw [← he]
    rcases S_dec hc with hcb | ⟨a, h1, h2, hca⟩
    · rw [hcb]
      exact csInf_le Tfin.bddBelow (Or.inl rfl)
    · calc sInf T ≤ sInf (g '' {c | c = a ∨ Prec σ c a}) :=
            csInf_le Tfin.bddBelow (Or.inr ⟨a, h1, h2, rfl⟩)
        _ ≤ g c := csInf_le (fin a).bddBelow ⟨c, hca, rfl⟩

lemma sup_eq {S1 S2 : Set ℝ} (h1 : S1.Finite) (hsub : S2 ⊆ S1) (hdom : ∀ x ∈ S1, ∃ y ∈ S2, x ≤ y)
    (hne : S2.Nonempty) : sSup S1 = sSup S2 := by
  apply le_antisymm
  · apply csSup_le (hne.mono hsub)
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hdom x hx
    exact hxy.trans (le_csSup ((h1.subset hsub).bddAbove) hy)
  · exact csSup_le_csSup h1.bddAbove hne hsub

lemma reduce {k : ℕ} (σ : SignalOrders 2 k) (ρ : Fin 2 → Profile 2 k → ℝ) (F : ℝ → ℝ → ℝ)
    (hF : ∀ a a' b, Prec σ a b → Prec σ a' b → ρ 1 a' ≤ ρ 1 a →
      F (ρ 1 a) (ρ 0 b) ≤ F (ρ 1 a') (ρ 0 b)) :
    sSup ({1} ∪ {r | ∃ a b, Prec σ a b ∧ r = F (ρ 1 a) (ρ 0 b)}) =
      sSup ({1} ∪ {r | ∃ b, (∃ a, Prec σ a b) ∧
        r = F (sInf (ρ 1 '' {a | Prec σ a b})) (ρ 0 b)}) := by
  have mem : ∀ b, (∃ a, Prec σ a b) → ∃ a', Prec σ a' b ∧
      sInf (ρ 1 '' {a | Prec σ a b}) = ρ 1 a' ∧ ∀ a, Prec σ a b → ρ 1 a' ≤ ρ 1 a := by
    rintro b ⟨a0, ha0⟩
    have hne : (ρ 1 '' {a | Prec σ a b}).Nonempty := ⟨_, a0, ha0, rfl⟩
    have hfin : (ρ 1 '' {a | Prec σ a b}).Finite := Set.toFinite _
    obtain ⟨a', ha', he⟩ := hne.csInf_mem hfin
    refine ⟨a', ha', he.symm, fun a ha => ?_⟩
    rw [he]; exact csInf_le hfin.bddBelow ⟨a, ha, rfl⟩
  apply sup_eq
  · apply Set.Finite.union (Set.finite_singleton _)
    have : {r | ∃ a b, Prec σ a b ∧ r = F (ρ 1 a) (ρ 0 b)} ⊆
        Set.range (fun p : Profile 2 k × Profile 2 k => F (ρ 1 p.1) (ρ 0 p.2)) := by
      rintro r ⟨a, b, -, rfl⟩; exact ⟨(a, b), rfl⟩
    exact (Set.finite_range _).subset this
  · rintro r (hr | ⟨b, hb, rfl⟩)
    · exact Or.inl hr
    · obtain ⟨a', ha', he, -⟩ := mem b hb
      exact Or.inr ⟨a', b, ha', by rw [he]⟩
  · rintro x (hx | ⟨a, b, hab, rfl⟩)
    · exact ⟨x, Or.inl hx, le_rfl⟩
    · obtain ⟨a', ha', he, hmin⟩ := mem b ⟨a, hab⟩
      refine ⟨_, Or.inr ⟨b, ⟨a, hab⟩, rfl⟩, ?_⟩
      rw [he]; exact hF a a' b hab ha' (hmin a hab)
  · exact ⟨1, Or.inl rfl⟩

lemma cf_unfold (u v : ℝ) (h : ¬ (u = 1 ∧ v = 1)) :
    conflictF u v = (u * v - 1) / (u + v - 2) := by
  unfold conflictF; rw [if_neg h]

lemma cf_pos {u v : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v) (hv1 : v ≤ 1) :
    0 < conflictF u v := by
  by_cases h : u = 1 ∧ v = 1
  · unfold conflictF; rw [if_pos h]; norm_num
  rw [cf_unfold u v h]
  have hd : u + v - 2 < 0 := by
    by_contra hc; exact h ⟨by linarith, by linarith⟩
  have hn : u * v - 1 < 0 := by
    by_contra hc
    exact h ⟨by nlinarith, by nlinarith⟩
  exact div_pos_of_neg_of_neg hn hd

lemma cf_mono01 {u u' v : ℝ} (hu : 0 < u) (huu : u ≤ u') (hu1 : u' ≤ 1) (_hv : 0 < v)
    (hv1 : v ≤ 1) : conflictF u v ≤ conflictF u' v := by
  by_cases h' : u' = 1 ∧ v = 1
  · by_cases h : u = 1 ∧ v = 1
    · unfold conflictF; rw [if_pos h, if_pos h']
    · unfold conflictF; rw [if_neg h, if_pos h']
      obtain ⟨-, rfl⟩ := h'
      have : u < 1 := lt_of_le_of_ne (huu.trans hu1) (fun e => h ⟨e, rfl⟩)
      rw [div_le_iff_of_neg (by linarith)]; linarith
  · have h : ¬ (u = 1 ∧ v = 1) := fun e => h' ⟨by linarith [e.1], e.2⟩
    rw [cf_unfold u v h, cf_unfold u' v h']
    have hd : u + v - 2 < 0 := by
      by_contra hc; exact h ⟨by linarith, by linarith⟩
    have hd' : u' + v - 2 < 0 := by
      by_contra hc; exact h' ⟨by linarith, by linarith⟩
    rw [← neg_div_neg_eq, ← neg_div_neg_eq (u' * v - 1), div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr huu) (sq_nonneg (v - 1))]

lemma cf_mono1 {u u' v : ℝ} (hu : 1 ≤ u) (huu : u ≤ u') (hv : 1 ≤ v) :
    conflictF u v ≤ conflictF u' v := by
  by_cases h : u = 1 ∧ v = 1
  · by_cases h' : u' = 1 ∧ v = 1
    · unfold conflictF; rw [if_pos h, if_pos h']
    · unfold conflictF; rw [if_pos h, if_neg h']
      obtain ⟨-, rfl⟩ := h
      have : 1 < u' := lt_of_le_of_ne (hu.trans huu) (fun e => h' ⟨e.symm, rfl⟩)
      rw [le_div_iff₀ (by linarith)]; linarith
  · have h' : ¬ (u' = 1 ∧ v = 1) := fun e => h ⟨by linarith [e.1], e.2⟩
    rw [cf_unfold u v h, cf_unfold u' v h']
    have hd : 0 < u + v - 2 := by
      by_contra hc; exact h ⟨by linarith, by linarith⟩
    have hd' : 0 < u' + v - 2 := by linarith
    rw [div_le_div_iff₀ hd hd']
    nlinarith [mul_nonneg (sub_nonneg.mpr huu) (sq_nonneg (v - 1))]

theorem _root_.solution {k : ℕ} (σ : SignalOrders 2 k) :
    (∀ (g : Profile 2 k → ℝ) (b : Profile 2 k),
      sInf (g '' {a | a = b ∨ Prec σ a b}) =
        sInf ({g b} ∪ {d | ∃ a, arc σ a b ∧ a ≠ b ∧
          d = sInf (g '' {c | c = a ∨ Prec σ c a})})) ∧
    (∀ ρ : Fin 2 → Profile 2 k → ℝ, (∀ i s, 0 < ρ i s) →
      formulaD ρ σ = sSup ({1} ∪ {r | ∃ b, (∃ a, Prec σ a b) ∧
        r = min (1 / sInf (ρ 1 '' {a | Prec σ a b})) (1 / ρ 0 b)})) ∧
    (∀ ρ : Fin 2 → Profile 2 k → ℝ, (∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) →
      formulaV ρ σ = sSup ({1} ∪ {r | ∃ b, (∃ a, Prec σ a b) ∧
        r = 1 / conflictF (sInf (ρ 1 '' {a | Prec σ a b})) (ρ 0 b)})) ∧
    (∀ ρ : Fin 2 → Profile 2 k → ℝ, (∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) →
      formulaC ρ σ = sSup ({1} ∪ {r | ∃ b, (∃ a, Prec σ a b) ∧
        r = conflictF (1 / sInf (ρ 1 '' {a | Prec σ a b})) (1 / ρ 0 b)})) := by
  refine ⟨part1 σ, ?_, ?_, ?_⟩
  · intro ρ hρ
    exact reduce σ ρ (fun u w => min (1 / u) (1 / w)) (fun a a' b _ _ hle =>
      min_le_min_right _ (one_div_le_one_div_of_le (hρ 1 a') hle))
  · intro ρ hρ
    exact reduce σ ρ (fun u w => 1 / conflictF u w) (fun a a' b _ _ hle => by
      have p1 := hρ 1 a; have p2 := hρ 1 a'; have p0 := hρ 0 b
      exact one_div_le_one_div_of_le (cf_pos p2.1 p2.2 p0.1 p0.2)
        (cf_mono01 p2.1 hle p1.2 p0.1 p0.2))
  · intro ρ hρ
    exact reduce σ ρ (fun u w => conflictF (1 / u) (1 / w)) (fun a a' b _ _ hle => by
      have p1 := hρ 1 a; have p2 := hρ 1 a'; have p0 := hρ 0 b
      exact cf_mono1 (by rw [le_div_iff₀ p1.1]; linarith)
        (one_div_le_one_div_of_le p2.1 hle) (by rw [le_div_iff₀ p0.1]; linarith))

end InterdepComplexity.DP1
