-- Prove2me | solution 1 for OnlineMatchFrameworks.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:35:40.244036+00:00
-- url     : https://prove2.me/submissions/44f02e89-4666-4af5-ba60-ab6e7972bcf7

import Definitions.hex_59.hex_4a.Def_OnlineMatchFrameworks_StarPolicy
import Definitions.hex_16.hex_cf.Def_OnlineMatchFrameworks_PatienceModels

namespace OnlineMatchFrameworks.Supplement

/-- **Theorem 5.** arXiv:1907.03963v6, Theorem 5, p.23: "For maximizing the expected weight of the
matched item in the (item-dependent) Constant Hazard Rate patience model, it is optimal to probe items
in decreasing order of w_i p_i / (p_i + (1 − p_i) r_i)."

**Formalization Note.** The customer is `() : Unit`. `l` is any list of all the items, each once, in
nonincreasing order of the index; ties may be in any order. An item with `p_i = r_i = 0` has index `0`
by Lean's `x/0 = 0`: it can be neither bought nor make the customer leave, so its place is irrelevant.
Optimal means equal to the published star optimum over all items. -/
theorem theorem_5_p2o_stage3 {U : Type*} [Fintype U] [DecidableEq U]
    (G : OnlineMatchFrameworks.Instance U Unit) (r : U → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hS : ∀ l, G.surv () l = OnlineMatchFrameworks.hazardSurvival (fun i _ => r i) () l)
    (l : List U) (hnd : l.Nodup) (hall : ∀ i, i ∈ l)
    (hsorted : l.Pairwise fun i j =>
      G.w j * G.p j () / (G.p j () + (1 - G.p j ()) * r j) ≤
        G.w i * G.p i () / (G.p i () + (1 - G.p i ()) * r i)) :
    G.starValue () l = G.starOpt Finset.univ () := by
      have hnil : G.starValue () [] = 0 := by
        simp [OnlineMatchFrameworks.Instance.starValue]
      have hstep : ∀ x m, G.starValue () (x :: m) =
          G.w x * G.p x () + ((1 - r x) * (1 - G.p x ())) * G.starValue () m := by
        intro x m
        unfold OnlineMatchFrameworks.Instance.starValue OnlineMatchFrameworks.Instance.matchProb
          OnlineMatchFrameworks.Instance.reach
        refine (Fin.sum_univ_succ (n := m.length) _).trans ?_
        rw [Finset.mul_sum]
        simp only [hS, OnlineMatchFrameworks.hazardSurvival]
        simp [List.take_succ_cons]
        rw [mul_comm (G.p x ()) (G.w x)]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hp0 := fun u => G.p_nonneg u ()
      have hp1 := fun u => G.p_le_one u ()
      have hw0 := G.w_nonneg
      have hq0 : ∀ u, 0 ≤ (1 - r u) * (1 - G.p u ()) := fun u =>
        mul_nonneg (by linarith [hr1 u]) (by linarith [hp1 u])
      have ha0 : ∀ u, 0 ≤ G.w u * G.p u () := fun u => mul_nonneg (hw0 u) (hp0 u)
      have hnn : ∀ m, 0 ≤ G.starValue () m := by
        intro m
        induction m with
        | nil => rw [hnil]
        | cons x m ih => rw [hstep]; exact add_nonneg (ha0 x) (mul_nonneg (hq0 x) ih)
      have happ : ∀ m t, G.starValue () m ≤ G.starValue () (m ++ t) := by
        intro m t
        induction m with
        | nil => rw [hnil]; exact hnn _
        | cons x m ih =>
          rw [List.cons_append, hstep, hstep]
          linarith [mul_le_mul_of_nonneg_left ih (hq0 x)]
      have hswap : ∀ x y,
          G.w y * G.p y () / (G.p y () + (1 - G.p y ()) * r y) ≤
            G.w x * G.p x () / (G.p x () + (1 - G.p x ()) * r x) →
          G.w y * G.p y () * (1 - (1 - r x) * (1 - G.p x ())) ≤
            G.w x * G.p x () * (1 - (1 - r y) * (1 - G.p y ())) := by
        intro x y h
        have ex : 1 - (1 - r x) * (1 - G.p x ()) = G.p x () + (1 - G.p x ()) * r x := by ring
        have ey : 1 - (1 - r y) * (1 - G.p y ()) = G.p y () + (1 - G.p y ()) * r y := by ring
        rw [ex, ey]
        have dx0 : G.p x () ≤ G.p x () + (1 - G.p x ()) * r x := by
          nlinarith [hp1 x, hr0 x]
        have dy0 : G.p y () ≤ G.p y () + (1 - G.p y ()) * r y := by
          nlinarith [hp1 y, hr0 y]
        rcases (le_trans (hp0 x) dx0).lt_or_eq with hx | hx
        · rcases (le_trans (hp0 y) dy0).lt_or_eq with hy | hy
          · exact (div_le_div_iff₀ hy hx).1 h
          · have : G.p y () = 0 := le_antisymm (hy ▸ dy0) (hp0 y)
            rw [this]; nlinarith [ha0 x, hr0 y]
        · have : G.p x () = 0 := le_antisymm (hx ▸ dx0) (hp0 x)
          rw [← hx, this]; simp
      have hmove : ∀ (x : U) (m2 m1 : List U), (∀ y ∈ m1,
          G.w y * G.p y () / (G.p y () + (1 - G.p y ()) * r y) ≤
            G.w x * G.p x () / (G.p x () + (1 - G.p x ()) * r x)) →
          G.starValue () (m1 ++ x :: m2) ≤ G.starValue () (x :: (m1 ++ m2)) := by
        intro x m2 m1
        induction m1 with
        | nil => intro _; exact le_rfl
        | cons y m1 ih =>
          intro hy
          have h1 := ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
          have h2 := hswap x y (hy y List.mem_cons_self)
          have hS0 := hnn (m1 ++ m2)
          rw [List.cons_append, hstep, List.cons_append, hstep, hstep]
          rw [hstep] at h1
          have h3 := mul_le_mul_of_nonneg_left h1 (hq0 y)
          nlinarith [hq0 x, hq0 y, ha0 x, ha0 y]
      have hmain : ∀ l : List U, l.Pairwise (fun i j =>
          G.w j * G.p j () / (G.p j () + (1 - G.p j ()) * r j) ≤
            G.w i * G.p i () / (G.p i () + (1 - G.p i ()) * r i)) →
          ∀ m : List U, m.Nodup → (∀ u ∈ m, u ∈ l) → G.starValue () m ≤ G.starValue () l := by
        intro l
        induction l with
        | nil =>
          intro _ m _ hm
          cases m with
          | nil => exact le_rfl
          | cons y m => exact absurd (hm y List.mem_cons_self) (by simp)
        | cons x l' ih =>
          intro hs m hm hml
          rw [List.pairwise_cons] at hs
          obtain ⟨hx, hs'⟩ := hs
          by_cases hxm : x ∈ m
          · obtain ⟨m1, m2, rfl⟩ := List.append_of_mem hxm
            have hnd' : (m1 ++ m2).Nodup := by
              have := hm
              rw [List.nodup_append, List.nodup_cons] at this
              rw [List.nodup_append]
              refine ⟨this.1, this.2.1.2, fun a ha b hb => this.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
            have hxn : x ∉ m1 ++ m2 := by
              have := hm
              rw [List.nodup_append, List.nodup_cons] at this
              intro h
              rcases List.mem_append.1 h with h | h
              · exact this.2.2 x h x List.mem_cons_self rfl
              · exact this.2.1.1 h
            have hsub : ∀ u ∈ m1 ++ m2, u ∈ l' := by
              intro u hu
              have : u ∈ x :: l' := hml u (by
                rcases List.mem_append.1 hu with h | h
                · exact List.mem_append_left _ h
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
              rcases List.mem_cons.1 this with h | h
              · exact absurd (h ▸ hu) hxn
              · exact h
            have h1 := hmove x m2 m1 (fun y hy => hx y (hsub y (List.mem_append_left _ hy)))
            have h2 := ih hs' _ hnd' hsub
            rw [hstep] at h1
            rw [hstep]
            have := mul_le_mul_of_nonneg_left h2 (hq0 x)
            linarith
          · have hsub : ∀ u ∈ m, u ∈ l' := by
              intro u hu
              rcases List.mem_cons.1 (hml u hu) with h | h
              · exact absurd (h ▸ hu) hxm
              · exact h
            have h1 := happ m [x]
            have h2 := hmove x [] m (fun y hy => hx y (hsub y hy))
            have h3 := ih hs' m hm hsub
            rw [List.append_nil, hstep] at h2
            rw [hstep]
            have := mul_le_mul_of_nonneg_left h3 (hq0 x)
            linarith
      have hle : ∀ m : {l : OnlineMatchFrameworks.Policy U // ∀ u ∈ l.1, u ∈ (Finset.univ : Finset U)},
          G.starValue () m.1.1 ≤ G.starValue () l :=
        fun m => hmain l hsorted m.1.1 m.1.2 (fun u _ => hall u)
      unfold OnlineMatchFrameworks.Instance.starOpt
      have : Nonempty {l : OnlineMatchFrameworks.Policy U // ∀ u ∈ l.1, u ∈ (Finset.univ : Finset U)} :=
        ⟨⟨⟨l, hnd⟩, fun u _ => Finset.mem_univ u⟩⟩
      refine le_antisymm ?_ (ciSup_le hle)
      refine le_ciSup_of_le ⟨G.starValue () l, ?_⟩ ⟨⟨l, hnd⟩, fun u _ => Finset.mem_univ u⟩ le_rfl
      rintro _ ⟨m, rfl⟩
      exact hle m

end OnlineMatchFrameworks.Supplement

theorem solution : type_of% @OnlineMatchFrameworks.Supplement.theorem_5_p2o_stage3 := @OnlineMatchFrameworks.Supplement.theorem_5_p2o_stage3
