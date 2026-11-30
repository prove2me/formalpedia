-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_22_matching_closure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:46:09.71966+00:00
-- url     : https://prove2.me/submissions/f5c40cfa-30bf-44d0-a3b4-68e0b1f06e1b

import Mathlib

set_option autoImplicit false

theorem solution {n : ℕ} (σ : Equiv.Perm (Fin n)) (hfix : ∀ u, σ u ≠ u)
    (hinv : ∀ u, σ (σ u) = u) (a e : Fin n) (hae : a ≠ e) (τ : Fin n → Fin n)
    (hτ : ∀ u, τ u = if σ u = a then σ e else if σ u = e then σ a else σ u) :
    (∀ u, u ≠ a → u ≠ e → τ u ≠ a ∧ τ u ≠ e ∧ τ u ≠ u ∧ τ (τ u) = u) ∧
    (∀ x : Fin n → Bool,
      ((if ∀ u, Function.update (Function.update x a false) e true u ≠
            Function.update (Function.update x a false) e true (σ u) then (1 : ℂ) else 0) +
        (if ∀ u, Function.update (Function.update x a true) e false u ≠
            Function.update (Function.update x a true) e false (σ u) then (1 : ℂ) else 0)) =
      (if σ a = e then 2 else 1) *
        (if ∀ u, u ≠ a → u ≠ e → x u ≠ x (τ u) then 1 else 0)) := by
  have hσeq : ∀ u v, σ u = v ↔ u = σ v := by
    intro u v; constructor
    · rintro rfl; exact (hinv u).symm
    · rintro rfl; exact hinv v
  have inj : ∀ u v, σ u = σ v → u = v := fun u v h => σ.injective h
  have hσae : σ a ≠ a := hfix a
  have hσee : σ e ≠ e := hfix e
  have hσa_σe : σ a ≠ σ e := fun h => hae (inj _ _ h)
  -- part 1: τ is a perfect matching of the residual variables
  have part1 : ∀ u, u ≠ a → u ≠ e → τ u ≠ a ∧ τ u ≠ e ∧ τ u ≠ u ∧ τ (τ u) = u := by
    intro u hua hue
    by_cases hb : σ u = a
    · have hu : u = σ a := (hσeq u a).1 hb
      have hτu : τ u = σ e := by rw [hτ, if_pos hb]
      have h1 : σ e ≠ a := fun h => hue (by rw [hu]; exact ((hσeq e a).1 h).symm)
      refine ⟨by rw [hτu]; exact h1, by rw [hτu]; exact hσee,
        by rw [hτu, hu]; exact Ne.symm hσa_σe, ?_⟩
      rw [hτu, hτ, hinv, if_neg (Ne.symm hae), if_pos rfl, hu]
    · by_cases hc : σ u = e
      · have hu : u = σ e := (hσeq u e).1 hc
        have hτu : τ u = σ a := by rw [hτ, if_neg hb, if_pos hc]
        have h1 : σ a ≠ e := fun h => hua (by rw [hu]; exact ((hσeq a e).1 h).symm)
        refine ⟨by rw [hτu]; exact hσae, by rw [hτu]; exact h1,
          by rw [hτu, hu]; exact hσa_σe, ?_⟩
        rw [hτu, hτ, hinv, if_pos rfl, hu]
      · have hτu : τ u = σ u := by rw [hτ, if_neg hb, if_neg hc]
        refine ⟨by rw [hτu]; exact hb, by rw [hτu]; exact hc, by rw [hτu]; exact hfix u, ?_⟩
        rw [hτu, hτ, hinv, if_neg hua, if_neg hue]
  refine ⟨part1, ?_⟩
  intro x
  have ya : ∀ (α β : Bool), Function.update (Function.update x a α) e β a = α := by
    intro α β; rw [Function.update_of_ne hae, Function.update_self]
  have ye : ∀ (α β : Bool), Function.update (Function.update x a α) e β e = β := by
    intro α β; rw [Function.update_self]
  have yu : ∀ (α β : Bool) (u : Fin n), u ≠ a → u ≠ e →
      Function.update (Function.update x a α) e β u = x u := by
    intro α β u hua hue; rw [Function.update_of_ne hue, Function.update_of_ne hua]
  by_cases hm : σ a = e
  · -- a, e matched: the closed edge is deleted
    have hme : σ e = a := by rw [← hm, hinv]
    have hres : ∀ u, u ≠ a → u ≠ e → σ u ≠ a ∧ σ u ≠ e ∧ τ u = σ u := by
      intro u hua hue
      have h1 : σ u ≠ a := fun h => hue (by rw [(hσeq u a).1 h, hm])
      have h2 : σ u ≠ e := fun h => hua (by rw [(hσeq u e).1 h, hme])
      exact ⟨h1, h2, by rw [hτ, if_neg h1, if_neg h2]⟩
    have key : ∀ α β : Bool, α ≠ β →
        ((∀ u, Function.update (Function.update x a α) e β u ≠
            Function.update (Function.update x a α) e β (σ u)) ↔
          ∀ u, u ≠ a → u ≠ e → x u ≠ x (τ u)) := by
      intro α β hαβ
      constructor
      · intro h u hua hue
        have := h u
        obtain ⟨h1, h2, h3⟩ := hres u hua hue
        rwa [yu α β u hua hue, yu α β _ h1 h2, ← h3] at this
      · intro h u
        by_cases hua : u = a
        · subst hua; rw [hm, ya, ye]; exact hαβ
        by_cases hue : u = e
        · subst hue; rw [hme, ya, ye]; exact Ne.symm hαβ
        obtain ⟨h1, h2, h3⟩ := hres u hua hue
        rw [yu α β u hua hue, yu α β _ h1 h2, ← h3]; exact h u hua hue
    rw [if_pos hm]
    by_cases hQ : ∀ u, u ≠ a → u ≠ e → x u ≠ x (τ u)
    · rw [if_pos ((key false true (by decide)).2 hQ), if_pos ((key true false (by decide)).2 hQ),
        if_pos hQ]; norm_num
    · rw [if_neg (fun h => hQ ((key false true (by decide)).1 h)),
        if_neg (fun h => hQ ((key true false (by decide)).1 h)), if_neg hQ]; norm_num
  · -- a, e on different edges: their mates b, c are spliced
    set b := σ a with hbdef
    set c := σ e with hcdef
    have hb_a : b ≠ a := hσae
    have hc_e : c ≠ e := hσee
    have hb_e : b ≠ e := hm
    have hc_a : c ≠ a := fun h => hm (by rw [hbdef, ← h, hcdef, hinv])
    have hbc : b ≠ c := hσa_σe
    have hσb : σ b = a := hinv a
    have hσc : σ c = e := hinv e
    have hτb : τ b = c := by rw [hτ, if_pos hσb]
    have hτc : τ c = b := by rw [hτ, if_neg (by rw [hσc]; exact Ne.symm hae), if_pos hσc]
    have hres : ∀ u, u ≠ a → u ≠ e → u ≠ b → u ≠ c → σ u ≠ a ∧ σ u ≠ e ∧ τ u = σ u := by
      intro u hua hue hub huc
      have h1 : σ u ≠ a := fun h => hub ((hσeq u a).1 h)
      have h2 : σ u ≠ e := fun h => huc ((hσeq u e).1 h)
      exact ⟨h1, h2, by rw [hτ, if_neg h1, if_neg h2]⟩
    set R : Prop := ∀ u, u ≠ a → u ≠ e → u ≠ b → u ≠ c → x u ≠ x (σ u) with hR
    have key : ∀ α β : Bool,
        ((∀ u, Function.update (Function.update x a α) e β u ≠
            Function.update (Function.update x a α) e β (σ u)) ↔
          (α ≠ x b ∧ β ≠ x c ∧ R)) := by
      intro α β
      constructor
      · intro h
        refine ⟨?_, ?_, ?_⟩
        · have := h a; rwa [ya, ← hbdef, yu α β b hb_a hb_e] at this
        · have := h e; rwa [ye, ← hcdef, yu α β c hc_a hc_e] at this
        · intro u hua hue hub huc
          have := h u
          obtain ⟨h1, h2, _⟩ := hres u hua hue hub huc
          rwa [yu α β u hua hue, yu α β _ h1 h2] at this
      · rintro ⟨h1, h2, h3⟩ u
        by_cases hua : u = a
        · subst hua; rw [ya, ← hbdef, yu α β b hb_a hb_e]; exact h1
        by_cases hue : u = e
        · subst hue; rw [ye, ← hcdef, yu α β c hc_a hc_e]; exact h2
        by_cases hub : u = b
        · subst hub; rw [hσb, ya, yu α β _ hb_a hb_e]; exact Ne.symm h1
        by_cases huc : u = c
        · subst huc; rw [hσc, ye, yu α β _ hc_a hc_e]; exact Ne.symm h2
        obtain ⟨g1, g2, _⟩ := hres u hua hue hub huc
        rw [yu α β u hua hue, yu α β _ g1 g2]; exact h3 u hua hue hub huc
    have keyQ : (∀ u, u ≠ a → u ≠ e → x u ≠ x (τ u)) ↔ (x b ≠ x c ∧ R) := by
      constructor
      · intro h
        refine ⟨by have := h b hb_a hb_e; rwa [hτb] at this, ?_⟩
        intro u hua hue hub huc
        have := h u hua hue
        rwa [(hres u hua hue hub huc).2.2] at this
      · rintro ⟨h1, h2⟩ u hua hue
        by_cases hub : u = b
        · subst hub; rw [hτb]; exact h1
        by_cases huc : u = c
        · subst huc; rw [hτc]; exact Ne.symm h1
        rw [(hres u hua hue hub huc).2.2]; exact h2 u hua hue hub huc
    rw [if_neg hm, one_mul]
    simp only [key, keyQ]
    by_cases hRR : R
    · rcases hxb : x b <;> rcases hxc : x c <;> simp [hRR]
    · simp [hRR]
