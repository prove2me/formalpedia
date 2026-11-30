-- Prove2me | solution 1 for CoordBoundaries.Throughput.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:32:03.99528+00:00
-- url     : https://prove2.me/submissions/2da726f3-ac43-4a4f-b037-72bc7b532e9c

import Mathlib
import Definitions.hex_65.hex_ba.Def_CoordBoundaries_Throughput_Rounding
open Classical
namespace CoordBoundaries.Throughput
namespace ConfigSol
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)
theorem L31_prodProb_nonneg (ω : Tuple I P) : 0 ≤ s.prodProb ω :=
  Finset.prod_nonneg fun B _ => s.x_nonneg B (ω B)
theorem L31_Eprod_prod (φ : Fin P.len → Finset (Fin I.n) → ℝ) :
    s.Eprod (fun ω => ∏ B, φ B (ω B)) = ∏ B, ∑ C ∈ P.configs K B, s.x B C * φ B C := by
  unfold Eprod prodProb outcomes
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.prod_mul_distrib]
theorem L31_Eprod_add (f g : Tuple I P → ℝ) :
    s.Eprod (fun ω => f ω + g ω) = s.Eprod f + s.Eprod g := by
  unfold Eprod; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ => by ring
theorem L31_Eprod_sub (f g : Tuple I P → ℝ) :
    s.Eprod (fun ω => f ω - g ω) = s.Eprod f - s.Eprod g := by
  unfold Eprod; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun ω _ => by ring
theorem L31_Eprod_smul (c : ℝ) (f : Tuple I P → ℝ) :
    s.Eprod (fun ω => c * f ω) = c * s.Eprod f := by
  unfold Eprod; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
theorem L31_Eprod_sum {ι : Type*} (T : Finset ι) (f : ι → Tuple I P → ℝ) :
    s.Eprod (fun ω => ∑ i ∈ T, f i ω) = ∑ i ∈ T, s.Eprod (f i) := by
  unfold Eprod; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
theorem L31_Eprod_mono {f g : Tuple I P → ℝ} (h : ∀ ω ∈ outcomes P K, f ω ≤ g ω) :
    s.Eprod f ≤ s.Eprod g := by
  unfold Eprod
  exact Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (h ω hω) (s.L31_prodProb_nonneg ω)
theorem L31_Eprod_one : s.Eprod (fun _ => (1:ℝ)) = 1 := by
  have := s.L31_Eprod_prod (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one] at this
  rw [this]; exact Finset.prod_eq_one fun B _ => s.x_sum B
theorem L31_Eprod_const (c : ℝ) : s.Eprod (fun _ => c) = c := by
  have := s.L31_Eprod_smul c (fun _ => 1)
  simp only [mul_one] at this; rw [this, s.L31_Eprod_one, mul_one]
theorem L31_Eprod_congr {f g : Tuple I P → ℝ} (h : ∀ ω ∈ outcomes P K, f ω = g ω) :
    s.Eprod f = s.Eprod g :=
  le_antisymm (s.L31_Eprod_mono fun ω hω => (h ω hω).le) (s.L31_Eprod_mono fun ω hω => (h ω hω).ge)
theorem L31_Eprod_nonneg {f : Tuple I P → ℝ} (h : ∀ ω ∈ outcomes P K, 0 ≤ f ω) : 0 ≤ s.Eprod f := by
  have := s.L31_Eprod_mono (f := fun _ => 0) h
  rwa [s.L31_Eprod_const] at this
theorem L31_Eprod_prod_mul (φ ψ : Fin P.len → Finset (Fin I.n) → ℝ)
    (h : ∀ B, (∀ C, φ B C = 1) ∨ (∀ C, ψ B C = 1)) :
    s.Eprod (fun ω => (∏ B, φ B (ω B)) * ∏ B, ψ B (ω B)) =
      s.Eprod (fun ω => ∏ B, φ B (ω B)) * s.Eprod (fun ω => ∏ B, ψ B (ω B)) := by
  have e : (fun ω : Tuple I P => (∏ B, φ B (ω B)) * ∏ B, ψ B (ω B)) =
      fun ω => ∏ B, (φ B (ω B) * ψ B (ω B)) := by
    funext ω; rw [Finset.prod_mul_distrib]
  rw [e, s.L31_Eprod_prod (fun B C => φ B C * ψ B C), s.L31_Eprod_prod, s.L31_Eprod_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun B _ => ?_
  rcases h B with h1 | h1
  · simp only [h1, one_mul, mul_one, s.x_sum B]
  · simp only [h1, mul_one, s.x_sum B]
theorem L31_Eprod_coord (B0 : Fin P.len) (g : Finset (Fin I.n) → ℝ) :
    s.Eprod (fun ω => g (ω B0)) = ∑ C ∈ P.configs K B0, s.x B0 C * g C := by
  have := s.L31_Eprod_prod (fun B C => if B = B0 then g C else 1)
  have e : (fun ω : Tuple I P => ∏ B, (if B = B0 then g (ω B) else 1)) = fun ω => g (ω B0) := by
    funext ω; rw [Finset.prod_ite_eq' Finset.univ B0]; simp
  rw [e] at this; rw [this]
  rw [Finset.prod_eq_single B0]
  · simp
  · intro B _ hB; simp [hB, s.x_sum B]
  · simp
theorem L31_Eprod_coord_pair (B0 B1 : Fin P.len) (hne : B0 ≠ B1) (g h : Finset (Fin I.n) → ℝ) :
    s.Eprod (fun ω => g (ω B0) * h (ω B1)) =
      s.Eprod (fun ω => g (ω B0)) * s.Eprod (fun ω => h (ω B1)) := by
  have key := s.L31_Eprod_prod_mul (fun B C => if B = B0 then g C else 1)
    (fun B C => if B = B1 then h C else 1) (fun B => by
      by_cases hB : B = B0
      · right; intro C; simp [show B ≠ B1 from hB ▸ hne]
      · left; intro C; simp [hB])
  have e1 : ∀ ω : Tuple I P, ∏ B, (if B = B0 then g (ω B) else 1) = g (ω B0) := fun ω => by
    rw [Finset.prod_ite_eq' Finset.univ B0]; simp
  have e2 : ∀ ω : Tuple I P, ∏ B, (if B = B1 then h (ω B) else 1) = h (ω B1) := fun ω => by
    rw [Finset.prod_ite_eq' Finset.univ B1]; simp
  simp only [e1, e2] at key
  exact key
theorem L31_cheb (X : Tuple I P → ℝ) (c μ t : ℝ) (ht : 0 < t) (hc : c ≤ μ - t) :
    s.Eprod (fun ω => if X ω < c then 1 else 0) ≤ s.Eprod (fun ω => (X ω - μ) ^ 2) / t ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm, ← s.L31_Eprod_smul (t^2) (fun ω => if X ω < c then 1 else 0)]
  refine s.L31_Eprod_mono fun ω _ => ?_
  split_ifs with h
  · have : t ≤ μ - X ω := by linarith
    nlinarith
  · simp only [mul_zero]; positivity
theorem L31_var_sum_le {ι : Type*} (T : Finset ι) (X : ι → Tuple I P → ℝ) (rel : ι → ι → Prop)
    (hsymm : ∀ i j, rel i j → rel j i)
    (hzero : ∀ i ∈ T, ∀ j ∈ T, ¬ rel i j →
      s.Eprod (fun ω => (X i ω - s.Eprod (X i)) * (X j ω - s.Eprod (X j))) = 0) :
    s.Eprod (fun ω => (∑ i ∈ T, X i ω - s.Eprod (fun ω => ∑ i ∈ T, X i ω)) ^ 2) ≤
      ∑ i ∈ T, s.Eprod (fun ω => (X i ω - s.Eprod (X i)) ^ 2) * ((T.filter (rel i)).card : ℝ) := by
  set μ := fun i => s.Eprod (X i)
  set v := fun i => s.Eprod (fun ω => (X i ω - μ i) ^ 2)
  have hE : s.Eprod (fun ω => ∑ i ∈ T, X i ω) = ∑ i ∈ T, μ i := s.L31_Eprod_sum T X
  have e1 : (fun ω => (∑ i ∈ T, X i ω - s.Eprod (fun ω => ∑ i ∈ T, X i ω)) ^ 2) =
      fun ω => ∑ i ∈ T, ∑ j ∈ T, (X i ω - μ i) * (X j ω - μ j) := by
    funext ω; rw [hE, ← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
  rw [e1, s.L31_Eprod_sum]
  have hc : ∀ i ∈ T, ∀ j ∈ T, s.Eprod (fun ω => ∑ k ∈ ({j} : Finset ι), (X i ω - μ i) * (X k ω - μ k)) ≤
      if rel i j then (v i + v j) / 2 else 0 := by
    intro i hi j hj
    simp only [Finset.sum_singleton]
    split_ifs with hr
    · rw [show (v i + v j) / 2 = s.Eprod (fun ω => ((X i ω - μ i) ^ 2 + (X j ω - μ j) ^ 2) / 2) by
        rw [show (fun ω => ((X i ω - μ i) ^ 2 + (X j ω - μ j) ^ 2) / 2) =
          fun ω => (1/2:ℝ) * ((X i ω - μ i) ^ 2 + (X j ω - μ j) ^ 2) by funext ω; ring,
          s.L31_Eprod_smul, s.L31_Eprod_add]; ring]
      exact s.L31_Eprod_mono fun ω _ => by nlinarith [sq_nonneg (X i ω - μ i - (X j ω - μ j))]
    · exact (hzero i hi j hj hr).le
  calc ∑ i ∈ T, s.Eprod (fun ω => ∑ j ∈ T, (X i ω - μ i) * (X j ω - μ j))
      = ∑ i ∈ T, ∑ j ∈ T, s.Eprod (fun ω => ∑ k ∈ ({j} : Finset ι), (X i ω - μ i) * (X k ω - μ k)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [s.L31_Eprod_sum]; simp only [Finset.sum_singleton]
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, (if rel i j then (v i + v j) / 2 else 0) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hc i hi j hj
    _ = ∑ i ∈ T, ∑ j ∈ T, (if rel i j then v i else 0) := by
        have h1 : ∑ i ∈ T, ∑ j ∈ T, (if rel i j then v j else 0) =
            ∑ i ∈ T, ∑ j ∈ T, (if rel i j then v i else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases h : rel i j
          · simp [h, hsymm i j h]
          · have : ¬ rel j i := fun h' => h (hsymm j i h')
            simp [h, this]
        have h2 : ∀ i j, (if rel i j then (v i + v j) / 2 else 0) =
            ((if rel i j then v i else 0) + (if rel i j then v j else 0)) / 2 := by
          intro i j; split_ifs <;> ring
        simp only [h2, ← Finset.sum_div, Finset.sum_add_distrib, h1]; ring
    _ = ∑ i ∈ T, v i * ((T.filter (rel i)).card : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
theorem L31_var_le_sq (X : Tuple I P → ℝ) :
    s.Eprod (fun ω => (X ω - s.Eprod X) ^ 2) ≤ s.Eprod (fun ω => X ω ^ 2) := by
  have : s.Eprod (fun ω => (X ω - s.Eprod X) ^ 2) =
      s.Eprod (fun ω => X ω ^ 2) - (s.Eprod X) ^ 2 := by
    have e : (fun ω => (X ω - s.Eprod X) ^ 2) =
        fun ω => (X ω ^ 2 + (-2 * s.Eprod X) * X ω) + (s.Eprod X) ^ 2 := by funext ω; ring
    rw [e, s.L31_Eprod_add, s.L31_Eprod_add, s.L31_Eprod_smul, s.L31_Eprod_const]; ring
  rw [this]; nlinarith [sq_nonneg (s.Eprod X)]
end ConfigSol
end CoordBoundaries.Throughput
open Classical
namespace CoordBoundaries.Throughput
namespace ConfigSol
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)
noncomputable def L31_zS (j : Fin I.n) (S : ℕ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin P.len => P.sb k = S),
    (if (k : ℕ) ≠ P.BL j ∧ (k : ℕ) ≠ P.BR j then s.y j k else 0)
noncomputable def L31_glob (P : Partition I.T) : Finset (Fin I.n) := Finset.univ.filter P.IsGlobal
noncomputable def L31_ZS (S : ℕ) : ℝ := ∑ j ∈ L31_glob P, s.L31_zS j S
def L31_key (I : Instance) (j : Fin I.n) : ℕ := ((∑ k, I.p k) - I.p j) * I.n + j.val
noncomputable def L31_t (S : ℕ) (j : Fin I.n) : ℝ :=
  ∑ k ∈ (L31_glob P).filter (fun k => L31_key I k < L31_key I j), s.L31_zS k S
noncomputable def L31_g (S : ℕ) (j : Fin I.n) (c : ℝ) : ℝ :=
  min (s.L31_t S j + s.L31_zS j S) c - min (s.L31_t S j) c
noncomputable def L31_h (q : ℕ) (S : ℕ) : ℝ := s.L31_ZS S / (q : ℝ)
noncomputable def L31_ov (q : ℕ) (S : ℕ) (j : Fin I.n) (l : ℕ) : ℝ :=
  s.L31_g S j (((l : ℝ) + 1) * s.L31_h q S) - s.L31_g S j ((l : ℝ) * s.L31_h q S)
theorem L31_y_nonneg (j : Fin I.n) (k : Fin P.len) : 0 ≤ s.y j k :=
  Finset.sum_nonneg fun C _ => s.x_nonneg k C
theorem L31_zS_nonneg (j : Fin I.n) (S : ℕ) : 0 ≤ s.L31_zS j S :=
  Finset.sum_nonneg fun k _ => by split_ifs; exact s.L31_y_nonneg j k; exact le_refl _
theorem L31_ZS_nonneg (S : ℕ) : 0 ≤ s.L31_ZS S := Finset.sum_nonneg fun j _ => s.L31_zS_nonneg j S
theorem L31_t_nonneg (S : ℕ) (j : Fin I.n) : 0 ≤ s.L31_t S j :=
  Finset.sum_nonneg fun k _ => s.L31_zS_nonneg k S
theorem L31_h_nonneg (q S : ℕ) : 0 ≤ s.L31_h q S := div_nonneg (s.L31_ZS_nonneg S) (Nat.cast_nonneg q)
theorem L31_key_inj : Function.Injective (L31_key I) := by
  intro j j' h
  unfold L31_key at h
  have h1 := congrArg (· % I.n) h
  simp only [Nat.mul_add_mod_of_lt j.isLt, Nat.mul_add_mod_of_lt j'.isLt] at h1
  exact Fin.ext h1
theorem L31_key_le (j j' : Fin I.n) (h : L31_key I j' ≤ L31_key I j) : I.p j ≤ I.p j' := by
  by_contra hlt
  push Not at hlt
  unfold L31_key at h
  have hpj : I.p j ≤ ∑ k, I.p k := Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
  have hpj' : I.p j' ≤ ∑ k, I.p k := Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_univ j')
  have hab : (∑ k, I.p k) - I.p j + 1 ≤ (∑ k, I.p k) - I.p j' := by omega
  have := Nat.mul_le_mul_right I.n hab
  have := j.isLt
  nlinarith
theorem L31_tile_aux (G : Finset (Fin I.n)) (z : Fin I.n → ℝ) (c : ℝ) :
    ∑ j ∈ G, (min ((∑ k ∈ G.filter (fun k => L31_key I k < L31_key I j), z k) + z j) c -
        min (∑ k ∈ G.filter (fun k => L31_key I k < L31_key I j), z k) c) =
      min (∑ k ∈ G, z k) c - min 0 c := by
  induction G using Finset.induction_on_max_value (L31_key I) with
  | empty => simp
  | insert a G ha hmax ih =>
    have hlt : ∀ x ∈ G, L31_key I x < L31_key I a := fun x hx =>
      lt_of_le_of_ne (hmax x hx) (fun e => ha (L31_key_inj e ▸ hx))
    have hfa : (insert a G).filter (fun k => L31_key I k < L31_key I a) = G := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, h⟩
        · exact absurd h (lt_irrefl _)
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hlt x hx⟩
    have hfx : ∀ x ∈ G, (insert a G).filter (fun k => L31_key I k < L31_key I x) =
        G.filter (fun k => L31_key I k < L31_key I x) := by
      intro x hx; ext y; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hy, h⟩
        · exact absurd (lt_trans h (hlt x hx)) (lt_irrefl _)
        · exact ⟨hy, h⟩
      · rintro ⟨hy, h⟩; exact ⟨Or.inr hy, h⟩
    have hrest : ∑ x ∈ G, (min ((∑ k ∈ (insert a G).filter (fun k => L31_key I k < L31_key I x), z k) + z x) c -
        min (∑ k ∈ (insert a G).filter (fun k => L31_key I k < L31_key I x), z k) c) =
        ∑ x ∈ G, (min ((∑ k ∈ G.filter (fun k => L31_key I k < L31_key I x), z k) + z x) c -
        min (∑ k ∈ G.filter (fun k => L31_key I k < L31_key I x), z k) c) :=
      Finset.sum_congr rfl (fun x hx => by rw [hfx x hx])
    rw [Finset.sum_insert ha, hfa, hrest, ih, Finset.sum_insert ha (f := z), add_comm (z a)]
    ring
theorem L31_sum_g (S : ℕ) (c : ℝ) :
    ∑ j ∈ L31_glob P, s.L31_g S j c = min (s.L31_ZS S) c - min 0 c :=
  L31_tile_aux (L31_glob P) (fun k => s.L31_zS k S) c
theorem L31_min_inc (a b c1 c2 : ℝ) (hab : a ≤ b) (hc : c1 ≤ c2) :
    0 ≤ (min b c2 - min a c2) - (min b c1 - min a c1) := by
  simp only [min_def]; split_ifs <;> linarith
theorem L31_ov_nonneg (q S : ℕ) (j : Fin I.n) (l : ℕ) : 0 ≤ s.L31_ov q S j l := by
  unfold L31_ov L31_g
  exact L31_min_inc _ _ _ _ (by linarith [s.L31_zS_nonneg j S])
    (mul_le_mul_of_nonneg_right (by linarith) (s.L31_h_nonneg q S))
theorem L31_t_add_le (S : ℕ) (j : Fin I.n) (hj : j ∈ L31_glob P) :
    s.L31_t S j + s.L31_zS j S ≤ s.L31_ZS S := by
  unfold L31_t L31_ZS
  have hsub : insert j ((L31_glob P).filter (fun k => L31_key I k < L31_key I j)) ⊆ L31_glob P := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨hx, _⟩; exact hj; exact hx
  have hnot : j ∉ (L31_glob P).filter (fun k => L31_key I k < L31_key I j) := by simp
  calc _ = ∑ k ∈ insert j ((L31_glob P).filter (fun k => L31_key I k < L31_key I j)), s.L31_zS k S := by
          rw [Finset.sum_insert hnot]; ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => s.L31_zS_nonneg k S)
theorem L31_sum_ov_l (q S : ℕ) (hq : 1 ≤ q) (j : Fin I.n) (hj : j ∈ L31_glob P) :
    ∑ l ∈ Finset.range q, s.L31_ov q S j l = s.L31_zS j S := by
  unfold L31_ov
  simp_rw [show ∀ l : ℕ, ((l:ℝ) + 1) = ((l + 1 : ℕ) : ℝ) from fun l => by push_cast; ring]
  rw [Finset.sum_range_sub (fun l : ℕ => s.L31_g S j ((l : ℝ) * s.L31_h q S))]
  push_cast
  have hq' : (q : ℝ) * s.L31_h q S = s.L31_ZS S := by
    unfold L31_h; field_simp
  rw [hq']
  have h1 := s.L31_t_add_le S j hj
  have h2 := s.L31_t_nonneg S j
  have h3 := s.L31_zS_nonneg j S
  unfold L31_g
  simp only [zero_mul]
  rw [min_eq_left h1, min_eq_left (by linarith), min_eq_right (by linarith), min_eq_right h2]
  ring
theorem L31_sum_ov_j (q S : ℕ) (hq : 1 ≤ q) (l : ℕ) (hl : l < q) :
    ∑ j ∈ L31_glob P, s.L31_ov q S j l = s.L31_h q S := by
  unfold L31_ov
  rw [Finset.sum_sub_distrib, s.L31_sum_g, s.L31_sum_g]
  have hh := s.L31_h_nonneg q S
  have hq' : (q : ℝ) * s.L31_h q S = s.L31_ZS S := by
    unfold L31_h; field_simp
  have hl' : ((l : ℝ) + 1) * s.L31_h q S ≤ s.L31_ZS S := by
    rw [← hq']; apply mul_le_mul_of_nonneg_right _ hh
    have : (l : ℝ) + 1 ≤ q := by exact_mod_cast hl
    exact this
  have hl0 : 0 ≤ (l : ℝ) * s.L31_h q S := mul_nonneg (Nat.cast_nonneg l) hh
  have hl1 : 0 ≤ ((l : ℝ) + 1) * s.L31_h q S := by positivity
  rw [min_eq_right hl', min_eq_left hl1, min_eq_right (show (l:ℝ) * s.L31_h q S ≤ s.L31_ZS S by nlinarith),
    min_eq_left hl0]
  ring
theorem L31_ov_le (q S : ℕ) (hq : 1 ≤ q) (j : Fin I.n) (hj : j ∈ L31_glob P) (l : ℕ) (hl : l < q) :
    s.L31_ov q S j l ≤ s.L31_zS j S := by
  rw [← s.L31_sum_ov_l q S hq j hj]
  exact Finset.single_le_sum (fun l _ => s.L31_ov_nonneg q S j l) (Finset.mem_range.2 hl)
theorem L31_ov_pos_cond (q S : ℕ) (j : Fin I.n) (l : ℕ) (h : 0 < s.L31_ov q S j l) :
    (l : ℝ) * s.L31_h q S < s.L31_t S j + s.L31_zS j S ∧
      s.L31_t S j < ((l : ℝ) + 1) * s.L31_h q S := by
  unfold L31_ov L31_g at h
  constructor
  · by_contra hc; push Not at hc
    have hh := s.L31_h_nonneg q S
    have : (l : ℝ) * s.L31_h q S ≤ ((l : ℝ) + 1) * s.L31_h q S := by nlinarith
    have h3 := s.L31_zS_nonneg j S
    rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left hc,
      min_eq_left (by linarith)] at h
    linarith
  · by_contra hc; push Not at hc
    have hh := s.L31_h_nonneg q S
    have : (l : ℝ) * s.L31_h q S ≤ ((l : ℝ) + 1) * s.L31_h q S := by nlinarith
    have h3 := s.L31_zS_nonneg j S
    rw [min_eq_right (by linarith), min_eq_right hc, min_eq_right (by linarith),
      min_eq_right (by linarith)] at h
    linarith
theorem L31_order (q S : ℕ) (j j' : Fin I.n) (hj : j ∈ L31_glob P) (l : ℕ)
    (h1 : 0 < s.L31_ov q S j (l + 1)) (h2 : 0 < s.L31_ov q S j' l) : I.p j ≤ I.p j' := by
  apply L31_key_le
  by_contra hlt; push Not at hlt
  have c1 := (s.L31_ov_pos_cond q S j (l+1) h1).1
  have c2 := (s.L31_ov_pos_cond q S j' l h2).2
  push_cast at c1
  have : s.L31_t S j + s.L31_zS j S ≤ s.L31_t S j' := by
    unfold L31_t
    have hsub : insert j ((L31_glob P).filter (fun k => L31_key I k < L31_key I j)) ⊆
        (L31_glob P).filter (fun k => L31_key I k < L31_key I j') := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_filter] at hx ⊢
      rcases hx with rfl | ⟨hx, h⟩
      · exact ⟨hj, hlt⟩
      · exact ⟨hx, lt_trans h hlt⟩
    have hnot : j ∉ (L31_glob P).filter (fun k => L31_key I k < L31_key I j) := by simp
    calc _ = ∑ k ∈ insert j ((L31_glob P).filter (fun k => L31_key I k < L31_key I j)), s.L31_zS k S := by
            rw [Finset.sum_insert hnot]; ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => s.L31_zS_nonneg k S)
  linarith
end ConfigSol
end CoordBoundaries.Throughput
open Classical
namespace CoordBoundaries.Throughput
namespace ConfigSol
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)
theorem L31_own_spec (ω : Tuple I P) (j : Fin I.n) (t : ℕ) (σ : Slot I P)
    (h : ((toBlock P t).bind fun B => if j ∈ ω B then some (B, j) else none) = some σ) :
    σ.2 = j ∧ j ∈ ω σ.1 ∧ (σ.1 : ℕ) = t := by
  unfold toBlock at h
  split_ifs at h with h1
  · simp only [Option.bind_some] at h
    split_ifs at h with h2
    · simp only [Option.some.injEq] at h
      subst h; exact ⟨rfl, h2, rfl⟩
  · simp at h
theorem L31_init_spec (ω : Tuple I P) (j : Fin I.n) (σ : Slot I P) (h : initSlot P ω j = some σ) :
    σ.2 = j ∧ j ∈ ω σ.1 ∧ ((σ.1 : ℕ) = P.BL j ∨ (σ.1 : ℕ) = P.BR j) := by
  unfold initSlot at h
  simp only at h
  split_ifs at h
  · obtain ⟨a, b, c⟩ := L31_own_spec ω j _ σ h; exact ⟨a, b, Or.inl c⟩
  · cases hb : ((toBlock P (P.BL j)).bind fun B => if j ∈ ω B then some (B, j) else none) with
    | none =>
      rw [hb] at h; simp only [Option.orElse_none] at h
      obtain ⟨a, b, c⟩ := L31_own_spec ω j _ σ h; exact ⟨a, b, Or.inr c⟩
    | some σ' =>
      rw [hb] at h; simp only [Option.orElse_some, Option.some.injEq] at h
      subst h
      obtain ⟨a, b, c⟩ := L31_own_spec ω j _ σ' hb; exact ⟨a, b, Or.inl c⟩
theorem L31_atN_of_mem (ω : Tuple I P) (j : Fin I.n) (B : Fin P.len) (t : ℕ) (hB : (B : ℕ) = t)
    (hj : j ∈ ω B) : j ∈ atN ω t := by
  unfold atN; subst hB; simp [hj]
theorem L31_init_not_absent (ω : Tuple I P) (j : Fin I.n) (σ : Slot I P)
    (h : initSlot P ω j = some σ) : ¬ P.AbsentBoth ω j := by
  obtain ⟨_, h2, h3⟩ := L31_init_spec ω j σ h
  intro ha
  rcases h3 with h3 | h3
  · exact ha.1 (L31_atN_of_mem ω j σ.1 _ h3 h2)
  · exact ha.2 (L31_atN_of_mem ω j σ.1 _ h3 h2)
theorem L31_init_not_interior (ω : Tuple I P) (j : Fin I.n) (σ : Slot I P)
    (h : initSlot P ω j = some σ) : ¬ P.IsInterior σ := by
  obtain ⟨h1, _, h3⟩ := L31_init_spec ω j σ h
  intro hi; unfold Partition.IsInterior at hi; rw [h1] at hi
  rcases h3 with h3 | h3; exact hi.2.1 h3; exact hi.2.2 h3
theorem L31_exec_of_mem (ω : Tuple I P) (hω : ω ∈ outcomes P K) (B : Fin P.len) (j : Fin I.n)
    (hj : j ∈ ω B) : ∃ (i : Fin I.m) (u : ℝ), s.slotExec ω (B, j) = some (i, u) ∧
      (I.r j : ℝ) ≤ u ∧ u + I.p j ≤ I.d j ∧ (P.lo B : ℝ) ≤ u ∧ u + I.p j ≤ P.hi B := by
  have hC : ω B ∈ P.configs K B := by
    unfold outcomes at hω; rw [Fintype.mem_piFinset] at hω; exact hω B
  obtain ⟨hF, hsch, hex⟩ := s.store_ok B (ω B) hC
  have hsome : (s.store B (ω B) j).isSome := by
    have : j ∈ scheduled (s.store B (ω B)) := by rw [hsch]; exact hj
    unfold scheduled at this; simpa using this
  obtain ⟨⟨i, u⟩, hiu⟩ := Option.isSome_iff_exists.1 hsome
  refine ⟨i, u, ?_, (hF.1 j i u hiu).1, (hF.1 j i u hiu).2, (hex j i u hiu).1, (hex j i u hiu).2⟩
  unfold slotExec; simp [hj, hiu]
theorem L31_init_compat (ω : Tuple I P) (hω : ω ∈ outcomes P K) (j : Fin I.n) (σ : Slot I P)
    (h : initSlot P ω j = some σ) : s.Compat ω j σ := by
  obtain ⟨h1, h2, _⟩ := L31_init_spec ω j σ h
  obtain ⟨B, j'⟩ := σ
  simp only at h1 h2; subst h1
  obtain ⟨i, u, he, hr, hd, _, _⟩ := s.L31_exec_of_mem ω hω B j' h2
  refine ⟨i, u, he, ?_⟩
  rw [max_eq_right hr, min_eq_right hd]
theorem L31_init_sum_j (ω : Tuple I P) (j : Fin I.n) : ∑ σ, initFrac P ω j σ ≤ 1 := by
  unfold initFrac
  cases h : initSlot P ω j with
  | none => simp
  | some σ0 => simp
theorem L31_init_sum_σ (ω : Tuple I P) (σ : Slot I P) : ∑ j, initFrac P ω j σ ≤ 1 := by
  calc ∑ j, initFrac P ω j σ ≤ ∑ j, (if j = σ.2 then (1:ℝ) else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        unfold initFrac
        split_ifs with h1 h2
        · exact le_refl _
        · exact absurd (L31_init_spec ω j σ h1).1.symm h2
        · exact zero_le_one
        · exact le_refl _
    _ = 1 := by simp
theorem L31_init_nonneg (ω : Tuple I P) (j : Fin I.n) (σ : Slot I P) : 0 ≤ initFrac P ω j σ := by
  unfold initFrac; split_ifs <;> norm_num
theorem L31_yN_eq (j : Fin I.n) (t : ℕ) : s.yN j t = ∑ k : Fin P.len, (if (k : ℕ) = t then s.y j k else 0) := by
  unfold yN
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨t, h⟩]
    · simp
    · intro k _ hk; have : (k : ℕ) ≠ t := fun e => hk (Fin.ext e); simp [this]
    · simp
  · symm; refine Finset.sum_eq_zero fun k _ => ?_
    have : (k : ℕ) ≠ t := fun e => h (e ▸ k.isLt); simp [this]
theorem L31_zab (j : Fin I.n) (hj : P.IsGlobal j) : s.z j + s.a j + s.b j = s.yj j := by
  unfold z a b yj
  rw [Finset.sum_filter, s.L31_yN_eq, s.L31_yN_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Partition.IsGlobal at hj
  by_cases h1 : (k : ℕ) = P.BL j
  · have h2 : (k : ℕ) ≠ P.BR j := fun e => hj (h1 ▸ e)
    simp [h1, h2, hj]
  · by_cases h2 : (k : ℕ) = P.BR j
    · simp [h1, h2, Ne.symm hj]
    · simp [h1, h2]
theorem L31_yN_nonneg (j : Fin I.n) (t : ℕ) : 0 ≤ s.yN j t := by
  unfold yN; split_ifs; exact s.L31_y_nonneg j _; exact le_refl _
theorem L31_z_nonneg (j : Fin I.n) : 0 ≤ s.z j := Finset.sum_nonneg fun k _ => s.L31_y_nonneg j k
theorem L31_z_le_D (j : Fin I.n) (hj : P.IsGlobal j) : s.z j ≤ s.Dabs j := by
  have h1 := s.L31_zab j hj
  have h2 : s.yj j ≤ 1 := s.job_le j
  have ha := s.L31_yN_nonneg j (P.BL j)
  have hb := s.L31_yN_nonneg j (P.BR j)
  unfold Dabs a b; unfold a b at h1
  nlinarith [mul_nonneg ha hb]
theorem L31_zD_le_one (j : Fin I.n) (hj : P.IsGlobal j) :
    (if s.Dabs j = 0 then 0 else s.z j / s.Dabs j) ≤ 1 := by
  split_ifs with h
  · exact zero_le_one
  · have hD : 0 ≤ s.Dabs j := le_trans (s.L31_z_nonneg j) (s.L31_z_le_D j hj)
    exact div_le_one_of_le₀ (s.L31_z_le_D j hj) hD
theorem L31_D_nonneg (j : Fin I.n) (hj : P.IsGlobal j) : 0 ≤ s.Dabs j :=
  le_trans (s.L31_z_nonneg j) (s.L31_z_le_D j hj)
theorem L31_sum_zS (j : Fin I.n) :
    ∑ S ∈ Finset.univ.image P.sb, s.L31_zS j S = s.z j := by
  unfold L31_zS z
  rw [Finset.sum_fiberwise_of_maps_to (g := P.sb) (fun k _ => Finset.mem_image_of_mem _ (Finset.mem_univ k))
    (fun k => if (k : ℕ) ≠ P.BL j ∧ (k : ℕ) ≠ P.BR j then s.y j k else 0)]
  rw [Finset.sum_filter]
theorem L31_zS_le_z (j : Fin I.n) (S : ℕ) : s.L31_zS j S ≤ s.z j := by
  unfold L31_zS z
  rw [← Finset.sum_filter, Finset.filter_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.subset_univ _) |>.trans
    (by intro k hk; simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.2⟩))
    (fun k _ _ => s.L31_y_nonneg j k)
theorem L31_glob_of_zS (j : Fin I.n) (S : ℕ) (h : s.L31_zS j S ≠ 0) :
    ∀ k : Fin P.len, P.sb k = S → P.BlockInWindow j k := by
  unfold L31_zS at h
  obtain ⟨k0, hk0, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk0
  split_ifs at hne with hint
  · unfold y at hne
    obtain ⟨C, hC, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    simp only [Finset.mem_filter] at hC
    obtain ⟨hCc, hjC⟩ := hC
    unfold Partition.configs at hCc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hCc
    have hel := hCc.2.1 j hjC
    unfold Partition.Eligible at hel
    rcases hel with ⟨_, h2⟩ | ⟨_, h2 | h2 | h2⟩
    · exact absurd h2 hint.1
    · exact absurd h2 hint.1
    · exact absurd h2 hint.2
    · intro k hk; exact h2 k (hk.trans hk0.symm)
  · exact absurd rfl hne
theorem L31_global_of_zS (j : Fin I.n) (S : ℕ) (h : s.L31_zS j S ≠ 0) : P.IsGlobal j := by
  unfold L31_zS at h
  obtain ⟨k0, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hne with hint
  · unfold y at hne
    obtain ⟨C, hC, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    simp only [Finset.mem_filter] at hC
    obtain ⟨hCc, hjC⟩ := hC
    unfold Partition.configs at hCc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hCc
    have hel := hCc.2.1 j hjC
    unfold Partition.Eligible at hel
    rcases hel with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact absurd h2 hint.1
    · exact h1
  · exact absurd rfl hne
end ConfigSol
end CoordBoundaries.Throughput
open Classical
namespace CoordBoundaries.Throughput
namespace ConfigSol
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)
noncomputable def L31_cA (q S l : ℕ) (j : Fin I.n) : ℝ :=
  if s.Dabs j = 0 then 0 else s.L31_ov q S j l / s.Dabs j
noncomputable def L31_A (q : ℕ) (ω : Tuple I P) (S l : ℕ) (j : Fin I.n) : ℝ :=
  s.L31_cA q S l j * (if P.AbsentBoth ω j then 1 else 0)
noncomputable def L31_w (q S : ℕ) (j : Fin I.n) (l : ℕ) : ℝ :=
  if s.L31_zS j S = 0 then 0 else s.L31_ov q S j l / s.L31_zS j S
def L31_cand (ω : Tuple I P) (σ : Slot I P) : Prop := P.IsInterior σ ∧ σ.2 ∈ ω σ.1
noncomputable def L31_Nsl (q : ℕ) (ω : Tuple I P) (S l : ℕ) : ℝ :=
  ∑ σ : Slot I P, if L31_cand ω σ ∧ P.sb σ.1 = S then s.L31_w q S σ.2 l else 0
noncomputable def L31_Ysum (q : ℕ) (ω : Tuple I P) (S l : ℕ) : ℝ :=
  ∑ j ∈ L31_glob P, s.L31_A q ω S l j
noncomputable def L31_M (q : ℕ) (ω : Tuple I P) (S l : ℕ) : ℝ :=
  max (s.L31_Ysum q ω S (l + 1)) (s.L31_Nsl q ω S l)
noncomputable def L31_f (q : ℕ) (ω : Tuple I P) (j : Fin I.n) (σ : Slot I P) : ℝ :=
  if P.IsGlobal j ∧ L31_cand ω σ then
    ∑ l ∈ Finset.range (q - 1), s.L31_A q ω (P.sb σ.1) (l + 1) j * s.L31_w q (P.sb σ.1) σ.2 l /
      s.L31_M q ω (P.sb σ.1) l
  else 0
theorem L31_yN_le (j : Fin I.n) (t : ℕ) : s.yN j t ≤ 1 := by
  unfold yN; split_ifs
  · exact le_trans (Finset.single_le_sum (fun k _ => s.L31_y_nonneg j k) (Finset.mem_univ _)) (s.job_le j)
  · exact zero_le_one
theorem L31_D_nonneg' (j : Fin I.n) : 0 ≤ s.Dabs j := by
  unfold Dabs a b
  exact mul_nonneg (by linarith [s.L31_yN_le j (P.BL j)]) (by linarith [s.L31_yN_le j (P.BR j)])
theorem L31_cA_nonneg (q S l : ℕ) (j : Fin I.n) : 0 ≤ s.L31_cA q S l j := by
  unfold L31_cA; split_ifs
  · exact le_refl _
  · exact div_nonneg (s.L31_ov_nonneg q S j l) (s.L31_D_nonneg' j)
theorem L31_A_nonneg (q : ℕ) (ω : Tuple I P) (S l : ℕ) (j : Fin I.n) : 0 ≤ s.L31_A q ω S l j :=
  mul_nonneg (s.L31_cA_nonneg q S l j) (by split_ifs <;> norm_num)
theorem L31_w_nonneg (q S : ℕ) (j : Fin I.n) (l : ℕ) : 0 ≤ s.L31_w q S j l := by
  unfold L31_w; split_ifs
  · exact le_refl _
  · exact div_nonneg (s.L31_ov_nonneg q S j l) (s.L31_zS_nonneg j S)
theorem L31_Nsl_nonneg (q : ℕ) (ω : Tuple I P) (S l : ℕ) : 0 ≤ s.L31_Nsl q ω S l :=
  Finset.sum_nonneg fun σ _ => by split_ifs; exact s.L31_w_nonneg q S σ.2 l; exact le_refl _
theorem L31_Ysum_nonneg (q : ℕ) (ω : Tuple I P) (S l : ℕ) : 0 ≤ s.L31_Ysum q ω S l :=
  Finset.sum_nonneg fun j _ => s.L31_A_nonneg q ω S l j
theorem L31_M_nonneg (q : ℕ) (ω : Tuple I P) (S l : ℕ) : 0 ≤ s.L31_M q ω S l :=
  le_trans (s.L31_Nsl_nonneg q ω S l) (le_max_right _ _)
theorem L31_sum_w (q S : ℕ) (hq : 1 ≤ q) (j : Fin I.n) (hj : P.IsGlobal j) :
    ∑ l ∈ Finset.range q, s.L31_w q S j l ≤ 1 := by
  unfold L31_w
  by_cases h : s.L31_zS j S = 0
  · simp [h]
  · simp only [h, if_false]
    rw [← Finset.sum_div, s.L31_sum_ov_l q S hq j (by simp [L31_glob, hj]), div_self h]
theorem L31_sum_cA (q S : ℕ) (hq : 1 ≤ q) (j : Fin I.n) (hj : P.IsGlobal j) :
    ∑ l ∈ Finset.range q, s.L31_cA q S l j = if s.Dabs j = 0 then 0 else s.L31_zS j S / s.Dabs j := by
  unfold L31_cA
  by_cases h : s.Dabs j = 0
  · simp [h]
  · simp only [h, if_false]
    rw [← Finset.sum_div, s.L31_sum_ov_l q S hq j (by simp [L31_glob, hj])]
theorem L31_shift_le (q : ℕ) (hq : 1 ≤ q) (g : ℕ → ℝ) (hg : ∀ l, 0 ≤ g l) :
    ∑ l ∈ Finset.range (q - 1), g (l + 1) ≤ ∑ l ∈ Finset.range q, g l := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  rw [Finset.sum_range_succ', show r + 1 - 1 = r by omega]
  linarith [hg 0]
theorem L31_sub_le (q : ℕ) (g : ℕ → ℝ) (hg : ∀ l, 0 ≤ g l) :
    ∑ l ∈ Finset.range (q - 1), g l ≤ ∑ l ∈ Finset.range q, g l :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.sub_le q 1)) (fun l _ _ => hg l)
theorem L31_fiber (F : ℕ → Slot I P → ℝ) :
    ∑ σ : Slot I P, F (P.sb σ.1) σ =
      ∑ S ∈ Finset.univ.image P.sb, ∑ σ : Slot I P, (if P.sb σ.1 = S then F S σ else 0) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image P.sb)
    (g := fun σ : Slot I P => P.sb σ.1) (fun σ _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · rw [h]
  · rfl
theorem L31_div_max_le (x a b : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b) : x * b / max a b ≤ x := by
  rcases eq_or_lt_of_le (le_trans hb (le_max_right a b)) with h | h
  · rw [← h, div_zero]; exact hx
  · rw [mul_div_assoc]
    exact mul_le_of_le_one_right hx ((div_le_one h).2 (le_max_right _ _))
theorem L31_div_max_le' (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * x / max a b ≤ x := by
  rw [mul_comm, mul_comm (x)]
  rw [max_comm]; rw [mul_comm]; exact L31_div_max_le x b a hx ha
theorem L31_mul_div_max (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b / max a b = min a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · rw [← hb0]; simp; linarith
    · field_simp
  · rw [max_eq_left h, min_eq_right h]
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · rw [← ha0]; simp; linarith
    · field_simp
theorem L31_ite_sum (c1 c2 : Prop) [Decidable c1] [Decidable c2] (T : Finset ℕ) (a b m : ℕ → ℝ) :
    (if c1 then (if c2 then ∑ l ∈ T, a l * b l / m l else 0) else 0) =
      ∑ l ∈ T, (a l / m l) * (if c2 ∧ c1 then b l else 0) := by
  by_cases h1 : c1 <;> by_cases h2 : c2
  · simp only [h1, h2, if_true, and_self]; exact Finset.sum_congr rfl fun l _ => by ring
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
theorem L31_sum_f_j (q : ℕ) (ω : Tuple I P) (σ : Slot I P) :
    ∑ j, s.L31_f q ω j σ = if L31_cand ω σ then
      ∑ l ∈ Finset.range (q - 1), s.L31_Ysum q ω (P.sb σ.1) (l + 1) * s.L31_w q (P.sb σ.1) σ.2 l /
        s.L31_M q ω (P.sb σ.1) l else 0 := by
  unfold L31_f
  split_ifs with hc
  · simp only [hc, and_true]
    rw [← Finset.sum_filter]
    change ∑ j ∈ L31_glob P, _ = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold L31_Ysum
    rw [Finset.sum_mul, Finset.sum_div]
  · simp [hc]
theorem L31_f_slot_le (q : ℕ) (hq : 1 ≤ q) (ω : Tuple I P) (σ : Slot I P) :
    ∑ j, s.L31_f q ω j σ ≤ 1 := by
  rw [s.L31_sum_f_j]
  split_ifs with hc
  · have hg : P.IsGlobal σ.2 := hc.1.1
    calc _ ≤ ∑ l ∈ Finset.range (q - 1), s.L31_w q (P.sb σ.1) σ.2 l :=
          Finset.sum_le_sum fun l _ => by
            unfold L31_M
            exact L31_div_max_le' _ _ _ (s.L31_w_nonneg _ _ _ _) (s.L31_Ysum_nonneg _ _ _ _)
              (s.L31_Nsl_nonneg _ _ _ _)
      _ ≤ ∑ l ∈ Finset.range q, s.L31_w q (P.sb σ.1) σ.2 l :=
          L31_sub_le q (fun l => s.L31_w q (P.sb σ.1) σ.2 l) (fun l => s.L31_w_nonneg _ _ _ _)
      _ ≤ 1 := s.L31_sum_w q _ hq σ.2 hg
  · exact zero_le_one
noncomputable def L31_Fj (q : ℕ) (ω : Tuple I P) (j : Fin I.n) (S : ℕ) (σ : Slot I P) : ℝ :=
  if L31_cand ω σ then ∑ l ∈ Finset.range (q - 1),
    s.L31_A q ω S (l + 1) j * s.L31_w q S σ.2 l / s.L31_M q ω S l else 0
theorem L31_f_job_le (q : ℕ) (hq : 1 ≤ q) (ω : Tuple I P) (j : Fin I.n) (hj : P.IsGlobal j) :
    ∑ σ, s.L31_f q ω j σ ≤ (if s.Dabs j = 0 then 0 else s.z j / s.Dabs j) *
      (if P.AbsentBoth ω j then 1 else 0) := by
  have e1 : ∀ σ : Slot I P, s.L31_f q ω j σ = s.L31_Fj q ω j (P.sb σ.1) σ := by
    intro σ; unfold L31_f L31_Fj; simp only [hj, true_and]
  rw [Finset.sum_congr rfl (fun σ _ => e1 σ), L31_fiber (s.L31_Fj q ω j)]
  have e2 : ∀ S, ∑ σ : Slot I P, (if P.sb σ.1 = S then s.L31_Fj q ω j S σ else 0) =
      ∑ l ∈ Finset.range (q - 1), s.L31_A q ω S (l + 1) j * s.L31_Nsl q ω S l / s.L31_M q ω S l := by
    intro S
    unfold L31_Fj
    have : ∀ σ : Slot I P, (if P.sb σ.1 = S then (if L31_cand ω σ then
      ∑ l ∈ Finset.range (q - 1), s.L31_A q ω S (l + 1) j * s.L31_w q S σ.2 l / s.L31_M q ω S l
      else 0) else 0) = ∑ l ∈ Finset.range (q - 1), (s.L31_A q ω S (l + 1) j / s.L31_M q ω S l) *
        (if L31_cand ω σ ∧ P.sb σ.1 = S then s.L31_w q S σ.2 l else 0) := by
      intro σ
      exact L31_ite_sum _ _ _ (fun l => s.L31_A q ω S (l + 1) j) (fun l => s.L31_w q S σ.2 l)
        (fun l => s.L31_M q ω S l)
    rw [Finset.sum_congr rfl (fun σ _ => this σ), Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum]; unfold L31_Nsl; ring
  rw [Finset.sum_congr rfl (fun S _ => e2 S)]
  calc _ ≤ ∑ S ∈ Finset.univ.image P.sb, ∑ l ∈ Finset.range (q - 1), s.L31_A q ω S (l + 1) j :=
        Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun l _ => by
          unfold L31_M
          exact L31_div_max_le _ _ _ (s.L31_A_nonneg q ω S (l+1) j) (s.L31_Nsl_nonneg q ω S l)
    _ ≤ ∑ S ∈ Finset.univ.image P.sb, ∑ l ∈ Finset.range q, s.L31_A q ω S l j :=
        Finset.sum_le_sum fun S _ => L31_shift_le q hq (fun l => s.L31_A q ω S l j) (fun l => s.L31_A_nonneg _ _ _ _ _)
    _ = _ := by
        unfold L31_A
        simp_rw [← Finset.sum_mul]
        congr 1
        simp_rw [s.L31_sum_cA q _ hq j hj]
        by_cases hD : s.Dabs j = 0
        · simp [hD]
        · simp only [hD, if_false]; rw [← Finset.sum_div, s.L31_sum_zS]
theorem L31_total (q : ℕ) (ω : Tuple I P) :
    ∑ j, ∑ σ, s.L31_f q ω j σ = ∑ S ∈ Finset.univ.image P.sb, ∑ l ∈ Finset.range (q - 1),
      min (s.L31_Ysum q ω S (l + 1)) (s.L31_Nsl q ω S l) := by
  rw [Finset.sum_comm]
  simp_rw [s.L31_sum_f_j]
  rw [L31_fiber (fun S σ => if L31_cand ω σ then ∑ l ∈ Finset.range (q - 1),
    s.L31_Ysum q ω S (l + 1) * s.L31_w q S σ.2 l / s.L31_M q ω S l else 0)]
  refine Finset.sum_congr rfl fun S _ => ?_
  have : ∀ σ : Slot I P, (if P.sb σ.1 = S then (if L31_cand ω σ then ∑ l ∈ Finset.range (q - 1),
      s.L31_Ysum q ω S (l + 1) * s.L31_w q S σ.2 l / s.L31_M q ω S l else 0) else 0) =
      ∑ l ∈ Finset.range (q - 1), (s.L31_Ysum q ω S (l + 1) / s.L31_M q ω S l) *
        (if L31_cand ω σ ∧ P.sb σ.1 = S then s.L31_w q S σ.2 l else 0) := by
    intro σ
    exact L31_ite_sum _ _ _ (fun l => s.L31_Ysum q ω S (l + 1)) (fun l => s.L31_w q S σ.2 l)
      (fun l => s.L31_M q ω S l)
  rw [Finset.sum_congr rfl (fun σ _ => this σ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum]
  change s.L31_Ysum q ω S (l + 1) / s.L31_M q ω S l * s.L31_Nsl q ω S l = _
  rw [← L31_mul_div_max _ _ (s.L31_Ysum_nonneg _ _ _ _) (s.L31_Nsl_nonneg _ _ _ _)]
  unfold L31_M; ring
end ConfigSol
end CoordBoundaries.Throughput
open Classical
namespace CoordBoundaries.Throughput
namespace ConfigSol
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)
noncomputable def L31_indF (R : Finset (Fin P.len)) (j : Fin I.n) (ω : Tuple I P) : ℝ :=
  ∏ k, (if k ∈ R then (if j ∈ ω k then 0 else 1) else 1)
noncomputable def L31_Bd (P : Partition I.T) (j : Fin I.n) : Finset (Fin P.len) :=
  Finset.univ.filter (fun k : Fin P.len => (k : ℕ) = P.BL j ∨ (k : ℕ) = P.BR j)
noncomputable def L31_R (q : ℕ) (j : Fin I.n) : Finset (Fin P.len) :=
  (L31_Bd P j).filter (fun k => eta q ≤ s.y j k)
theorem L31_sum_notmem (k : Fin P.len) (j : Fin I.n) :
    ∑ C ∈ P.configs K k, s.x k C * (if j ∈ C then 0 else 1) = 1 - s.y j k := by
  have h1 : ∑ C ∈ P.configs K k, s.x k C * (if j ∈ C then 0 else 1) =
      ∑ C ∈ P.configs K k, s.x k C - ∑ C ∈ P.configs K k, (if j ∈ C then s.x k C else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun C _ => ?_
    split_ifs <;> ring
  rw [h1, s.x_sum k, ← Finset.sum_filter]; rfl
theorem L31_E_indF (R : Finset (Fin P.len)) (j : Fin I.n) :
    s.Eprod (L31_indF R j) = ∏ k ∈ R, (1 - s.y j k) := by
  unfold L31_indF
  rw [s.L31_Eprod_prod (fun k C => if k ∈ R then (if j ∈ C then 0 else 1) else 1)]
  have : ∀ k, ∑ C ∈ P.configs K k, s.x k C * (if k ∈ R then (if j ∈ C then 0 else 1) else 1) =
      if k ∈ R then 1 - s.y j k else 1 := by
    intro k; split_ifs
    · exact s.L31_sum_notmem k j
    · simp [s.x_sum k]
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter]
theorem L31_indF_nonneg (R : Finset (Fin P.len)) (j : Fin I.n) (ω : Tuple I P) :
    0 ≤ L31_indF R j ω := Finset.prod_nonneg fun k _ => by split_ifs <;> norm_num
theorem L31_indF_le_one (R : Finset (Fin P.len)) (j : Fin I.n) (ω : Tuple I P) :
    L31_indF R j ω ≤ 1 := Finset.prod_le_one (fun k _ => by split_ifs <;> norm_num)
    (fun k _ => by split_ifs <;> norm_num)
theorem L31_indF_eq (R : Finset (Fin P.len)) (j : Fin I.n) (ω : Tuple I P) :
    L31_indF R j ω = if ∀ k ∈ R, j ∉ ω k then 1 else 0 := by
  unfold L31_indF
  by_cases h : ∀ k ∈ R, j ∉ ω k
  · rw [if_pos h]; refine Finset.prod_eq_one fun k _ => ?_
    by_cases hk : k ∈ R
    · simp [hk, h k hk]
    · simp [hk]
  · rw [if_neg h]; simp only [not_forall, not_not] at h; obtain ⟨k, hk, hjk⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, hjk])
theorem L31_indF_mono (R R' : Finset (Fin P.len)) (h : R ⊆ R') (j : Fin I.n) (ω : Tuple I P) :
    L31_indF R' j ω ≤ L31_indF R j ω := by
  rw [L31_indF_eq, L31_indF_eq]
  split_ifs with h1 h2
  · exact le_refl _
  · exact absurd (fun k hk => h1 k (h hk)) h2
  · norm_num
  · exact le_refl _
theorem L31_absent_eq (ω : Tuple I P) (j : Fin I.n) :
    (if P.AbsentBoth ω j then (1:ℝ) else 0) = L31_indF (L31_Bd P j) j ω := by
  rw [L31_indF_eq]
  have : P.AbsentBoth ω j ↔ ∀ k ∈ L31_Bd P j, j ∉ ω k := by
    unfold Partition.AbsentBoth L31_Bd atN
    constructor
    · rintro ⟨h1, h2⟩ k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases hk with hk | hk
      · have hl : P.BL j < P.len := hk ▸ k.isLt
        rw [dif_pos hl] at h1
        have e : (⟨P.BL j, hl⟩ : Fin P.len) = k := Fin.ext hk.symm
        rwa [e] at h1
      · have hl : P.BR j < P.len := hk ▸ k.isLt
        rw [dif_pos hl] at h2
        have e : (⟨P.BR j, hl⟩ : Fin P.len) = k := Fin.ext hk.symm
        rwa [e] at h2
    · intro h
      constructor
      · split_ifs with hl
        · exact h ⟨_, hl⟩ (by simp)
        · simp
      · split_ifs with hl
        · exact h ⟨_, hl⟩ (by simp)
        · simp
  simp only [this]
theorem L31_prod_eqN (g : Fin P.len → ℝ) (t : ℕ) :
    ∏ k : Fin P.len, (if (k : ℕ) = t then g k else 1) = if h : t < P.len then g ⟨t, h⟩ else 1 := by
  split_ifs with h
  · rw [Finset.prod_eq_single ⟨t, h⟩]
    · simp
    · intro k _ hk; have : (k : ℕ) ≠ t := fun e => hk (Fin.ext e); simp [this]
    · simp
  · refine Finset.prod_eq_one fun k _ => ?_
    have : (k : ℕ) ≠ t := fun e => h (e ▸ k.isLt); simp [this]
theorem L31_prod_Bd (j : Fin I.n) (hj : P.IsGlobal j) :
    ∏ k ∈ L31_Bd P j, (1 - s.y j k) = s.Dabs j := by
  unfold L31_Bd
  rw [Finset.prod_filter]
  have : ∀ k : Fin P.len, (if (k : ℕ) = P.BL j ∨ (k : ℕ) = P.BR j then 1 - s.y j k else 1) =
      (if (k : ℕ) = P.BL j then 1 - s.y j k else 1) * (if (k : ℕ) = P.BR j then 1 - s.y j k else 1) := by
    intro k
    unfold Partition.IsGlobal at hj
    by_cases h1 : (k : ℕ) = P.BL j
    · have h2 : (k : ℕ) ≠ P.BR j := fun e => hj (h1 ▸ e)
      simp [h1, h2, hj]
    · by_cases h2 : (k : ℕ) = P.BR j
      · simp [h1, h2, Ne.symm hj]
      · simp [h1, h2]
  simp_rw [this]
  rw [Finset.prod_mul_distrib, L31_prod_eqN (fun k => 1 - s.y j k), L31_prod_eqN (fun k => 1 - s.y j k)]
  unfold Dabs a b yN
  split_ifs <;> simp
theorem L31_Bd_card (j : Fin I.n) : (L31_Bd P j).card ≤ 2 := by
  have hs : L31_Bd P j ⊆ (Finset.univ.filter (fun k : Fin P.len => (k : ℕ) = P.BL j)) ∪
      (Finset.univ.filter (fun k : Fin P.len => (k : ℕ) = P.BR j)) := by
    intro k hk; unfold L31_Bd at hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk
  have c1 : (Finset.univ.filter (fun k : Fin P.len => (k : ℕ) = P.BL j)).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter] at ha hb; exact Fin.ext (ha.2.trans hb.2.symm)
  have c2 : (Finset.univ.filter (fun k : Fin P.len => (k : ℕ) = P.BR j)).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter] at ha hb; exact Fin.ext (ha.2.trans hb.2.symm)
  calc _ ≤ _ := Finset.card_le_card hs
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 := by omega
noncomputable def L31_At (q : ℕ) (ω : Tuple I P) (S l : ℕ) (j : Fin I.n) : ℝ :=
  s.L31_cA q S l j * L31_indF (s.L31_R q j) j ω
noncomputable def L31_Yt (q : ℕ) (ω : Tuple I P) (S l : ℕ) : ℝ :=
  ∑ j ∈ L31_glob P, s.L31_At q ω S l j
theorem L31_A_eq (q : ℕ) (ω : Tuple I P) (S l : ℕ) (j : Fin I.n) :
    s.L31_A q ω S l j = s.L31_cA q S l j * L31_indF (L31_Bd P j) j ω := by
  unfold L31_A; rw [L31_absent_eq]
theorem L31_A_le_At (q : ℕ) (ω : Tuple I P) (S l : ℕ) (j : Fin I.n) :
    s.L31_A q ω S l j ≤ s.L31_At q ω S l j := by
  rw [L31_A_eq]; unfold L31_At
  exact mul_le_mul_of_nonneg_left (L31_indF_mono _ _ (Finset.filter_subset _ _) j ω)
    (s.L31_cA_nonneg q S l j)
theorem L31_Y_le_Yt (q : ℕ) (ω : Tuple I P) (S l : ℕ) : s.L31_Ysum q ω S l ≤ s.L31_Yt q ω S l :=
  Finset.sum_le_sum fun j _ => s.L31_A_le_At q ω S l j
theorem L31_At_nonneg (q : ℕ) (ω : Tuple I P) (S l : ℕ) (j : Fin I.n) : 0 ≤ s.L31_At q ω S l j :=
  mul_nonneg (s.L31_cA_nonneg q S l j) (L31_indF_nonneg _ _ _)
theorem L31_cA_le_one (q S l : ℕ) (hq : 1 ≤ q) (hl : l < q) (j : Fin I.n) (hj : P.IsGlobal j) :
    s.L31_cA q S l j ≤ 1 := by
  unfold L31_cA; split_ifs with hD
  · exact zero_le_one
  · have hD' : 0 < s.Dabs j := lt_of_le_of_ne (s.L31_D_nonneg' j) (Ne.symm hD)
    rw [div_le_one hD']
    calc _ ≤ s.L31_zS j S := s.L31_ov_le q S hq j (by simp [L31_glob, hj]) l hl
      _ ≤ s.z j := s.L31_zS_le_z j S
      _ ≤ _ := s.L31_z_le_D j hj
theorem L31_At_le_one (q : ℕ) (hq : 1 ≤ q) (ω : Tuple I P) (S l : ℕ) (hl : l < q) (j : Fin I.n)
    (hj : P.IsGlobal j) : s.L31_At q ω S l j ≤ 1 := by
  unfold L31_At
  exact le_trans (mul_le_of_le_one_right (s.L31_cA_nonneg q S l j) (L31_indF_le_one _ _ _))
    (s.L31_cA_le_one q S l hq hl j hj)
theorem L31_EA (q : ℕ) (hq : 1 ≤ q) (S l : ℕ) (hl : l < q) (j : Fin I.n) (hj : P.IsGlobal j) :
    s.Eprod (fun ω => s.L31_A q ω S l j) = s.L31_ov q S j l := by
  simp_rw [s.L31_A_eq]
  rw [s.L31_Eprod_smul, s.L31_E_indF, s.L31_prod_Bd j hj]
  unfold L31_cA
  split_ifs with hD
  · simp only [zero_mul]
    have h1 := s.L31_ov_le q S hq j (by simp [L31_glob, hj]) l hl
    have h2 := s.L31_zS_le_z j S
    have h3 := s.L31_z_le_D j hj
    have h4 := s.L31_ov_nonneg q S j l
    linarith
  · field_simp
theorem L31_EAt (q : ℕ) (S l : ℕ) (j : Fin I.n) :
    s.Eprod (fun ω => s.L31_At q ω S l j) = s.L31_cA q S l j * ∏ k ∈ s.L31_R q j, (1 - s.y j k) := by
  unfold L31_At; rw [s.L31_Eprod_smul, s.L31_E_indF]
theorem L31_drop_bound (q : ℕ) (hq : 100 ≤ q) (j : Fin I.n) :
    (1 - eta q) ^ 2 ≤ ∏ k ∈ L31_Bd P j \ s.L31_R q j, (1 - s.y j k) := by
  have he : eta q ≤ 1 / 100 := by
    unfold eta; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (100:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have he0 : 0 ≤ eta q := by unfold eta; positivity
  have hcard : (L31_Bd P j \ s.L31_R q j).card ≤ 2 :=
    le_trans (Finset.card_le_card Finset.sdiff_subset) (L31_Bd_card j)
  have h1 : (1 - eta q) ^ (L31_Bd P j \ s.L31_R q j).card ≤ ∏ k ∈ L31_Bd P j \ s.L31_R q j, (1 - s.y j k) := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => by linarith) ?_
    intro k hk
    simp only [L31_R, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hk
    have := hk.2 hk.1
    linarith
  calc (1 - eta q) ^ 2 ≤ (1 - eta q) ^ (L31_Bd P j \ s.L31_R q j).card :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hcard
    _ ≤ _ := h1
theorem L31_y_le_one (j : Fin I.n) (k : Fin P.len) : s.y j k ≤ 1 :=
  le_trans (Finset.single_le_sum (f := fun k => s.y j k) (fun k _ => s.L31_y_nonneg j k)
    (Finset.mem_univ k)) (s.job_le j)
theorem L31_EAt_le (q : ℕ) (hq : 100 ≤ q) (S l : ℕ) (hl : l < q) (j : Fin I.n) (hj : P.IsGlobal j) :
    s.Eprod (fun ω => s.L31_At q ω S l j) ≤ (1 + 3 * eta q) * s.L31_ov q S j l := by
  have hq1 : 1 ≤ q := by omega
  rw [s.L31_EAt]
  have hR : s.L31_R q j ⊆ L31_Bd P j := Finset.filter_subset _ _
  have hDXY : s.Dabs j = (∏ k ∈ L31_Bd P j \ s.L31_R q j, (1 - s.y j k)) *
      ∏ k ∈ s.L31_R q j, (1 - s.y j k) := by
    rw [Finset.prod_sdiff hR, s.L31_prod_Bd j hj]
  have hd := s.L31_drop_bound q hq j
  have he : eta q ≤ 1 / 100 := by
    unfold eta; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (100:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have he0 : 0 ≤ eta q := by unfold eta; positivity
  have hpR : 0 ≤ ∏ k ∈ s.L31_R q j, (1 - s.y j k) :=
    Finset.prod_nonneg fun k _ => by linarith [s.L31_y_le_one j k]
  have hov0 := s.L31_ov_nonneg q S j l
  set X := ∏ k ∈ L31_Bd P j \ s.L31_R q j, (1 - s.y j k)
  set Y := ∏ k ∈ s.L31_R q j, (1 - s.y j k)
  have key : 1 ≤ (1 + 3 * eta q) * X := by
    have : 1 ≤ (1 + 3 * eta q) * (1 - eta q) ^ 2 := by
      nlinarith [mul_nonneg he0 (by linarith : (0:ℝ) ≤ 1 - 5 * eta q), mul_nonneg he0 (mul_nonneg he0 he0)]
    nlinarith
  unfold L31_cA
  split_ifs with hD0
  · rw [zero_mul]; positivity
  · set c := s.L31_ov q S j l / s.Dabs j
    have hc : 0 ≤ c := div_nonneg hov0 (s.L31_D_nonneg' j)
    have hov : s.L31_ov q S j l = c * (X * Y) := by
      rw [← hDXY]; simp only [c]; field_simp
    rw [hov]
    have hcY : 0 ≤ c * Y := mul_nonneg hc hpR
    nlinarith
end ConfigSol
end CoordBoundaries.Throughput
open Classical
namespace CoordBoundaries.Throughput
namespace ConfigSol
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)
theorem L31_cov_zero (X Y : Tuple I P → ℝ)
    (h : s.Eprod (fun ω => X ω * Y ω) = s.Eprod X * s.Eprod Y) :
    s.Eprod (fun ω => (X ω - s.Eprod X) * (Y ω - s.Eprod Y)) = 0 := by
  have e : (fun ω => (X ω - s.Eprod X) * (Y ω - s.Eprod Y)) =
      fun ω => (X ω * Y ω - s.Eprod X * Y ω) - (s.Eprod Y * X ω - s.Eprod X * s.Eprod Y) := by
    funext ω; ring
  rw [e, s.L31_Eprod_sub, s.L31_Eprod_sub, s.L31_Eprod_sub, s.L31_Eprod_smul, s.L31_Eprod_smul,
    s.L31_Eprod_const, h]
  ring
theorem L31_indF_mul (R R' : Finset (Fin P.len)) (j j' : Fin I.n) (hd : Disjoint R R') :
    s.Eprod (fun ω => L31_indF R j ω * L31_indF R' j' ω) =
      s.Eprod (L31_indF R j) * s.Eprod (L31_indF R' j') := by
  unfold L31_indF
  exact s.L31_Eprod_prod_mul (fun k C => if k ∈ R then (if j ∈ C then 0 else 1) else 1)
    (fun k C => if k ∈ R' then (if j' ∈ C then 0 else 1) else 1) (fun k => by
      by_cases hk : k ∈ R
      · right; intro C; simp [Finset.disjoint_left.1 hd hk]
      · left; intro C; simp [hk])
theorem L31_At_cov (q S l : ℕ) (j j' : Fin I.n) (hd : Disjoint (s.L31_R q j) (s.L31_R q j')) :
    s.Eprod (fun ω => (s.L31_At q ω S l j - s.Eprod (fun ω => s.L31_At q ω S l j)) *
      (s.L31_At q ω S l j' - s.Eprod (fun ω => s.L31_At q ω S l j'))) = 0 := by
  refine s.L31_cov_zero (fun ω => s.L31_At q ω S l j) (fun ω => s.L31_At q ω S l j') ?_
  have e : ∀ ω, s.L31_At q ω S l j * s.L31_At q ω S l j' =
      (s.L31_cA q S l j * s.L31_cA q S l j') *
        (L31_indF (s.L31_R q j) j ω * L31_indF (s.L31_R q j') j' ω) := fun ω => by
    unfold L31_At; ring
  simp_rw [e]
  rw [s.L31_Eprod_smul, s.L31_indF_mul _ _ _ _ hd, s.L31_EAt, s.L31_EAt, s.L31_E_indF, s.L31_E_indF]
  ring
theorem L31_sum_y_jobs (k : Fin P.len) : ∑ j, s.y j k ≤ K := by
  unfold y
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  calc ∑ C ∈ P.configs K k, ∑ j, (if j ∈ C then s.x k C else 0)
        = ∑ C ∈ P.configs K k, (C.card : ℝ) * s.x k C := by
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ C ∈ P.configs K k, (K : ℝ) * s.x k C := Finset.sum_le_sum fun C hC =>
        mul_le_mul_of_nonneg_right (by
          have := (Finset.mem_filter.1 hC).2.1; exact_mod_cast this) (s.x_nonneg k C)
    _ = K := by rw [← Finset.mul_sum, s.x_sum k, mul_one]
theorem L31_count (q : ℕ) (hq : 1 ≤ q) (k : Fin P.len) (T : Finset (Fin I.n)) :
    (T.filter (fun j' => k ∈ s.L31_R q j')).card ≤ K * q := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h1 : ((T.filter (fun j' => k ∈ s.L31_R q j')).card : ℝ) * eta q ≤ K := by
    calc _ = ∑ j' ∈ T.filter (fun j' => k ∈ s.L31_R q j'), eta q := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j' ∈ T.filter (fun j' => k ∈ s.L31_R q j'), s.y j' k := Finset.sum_le_sum fun j' hj' => by
          have := (Finset.mem_filter.1 hj').2; unfold L31_R at this; exact (Finset.mem_filter.1 this).2
      _ ≤ ∑ j', s.y j' k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j' _ _ => s.L31_y_nonneg j' k)
      _ ≤ K := s.L31_sum_y_jobs k
  have : ((T.filter (fun j' => k ∈ s.L31_R q j')).card : ℝ) ≤ K * q := by
    unfold eta at h1; rw [mul_one_div, div_le_iff₀ hq'] at h1; exact h1
  exact_mod_cast this
theorem L31_deg (q : ℕ) (hq : 1 ≤ q) (j : Fin I.n) (T : Finset (Fin I.n)) :
    (T.filter (fun j' => ¬ Disjoint (s.L31_R q j) (s.L31_R q j'))).card ≤ 2 * (K * q) := by
  have hsub : T.filter (fun j' => ¬ Disjoint (s.L31_R q j) (s.L31_R q j')) ⊆
      (s.L31_R q j).biUnion (fun k => T.filter (fun j' => k ∈ s.L31_R q j')) := by
    intro j' hj'
    rw [Finset.mem_filter, Finset.not_disjoint_iff] at hj'
    obtain ⟨hT, k, hk1, hk2⟩ := hj'
    exact Finset.mem_biUnion.2 ⟨k, hk1, Finset.mem_filter.2 ⟨hT, hk2⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ s.L31_R q j, (T.filter (fun j' => k ∈ s.L31_R q j')).card := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ s.L31_R q j, K * q := Finset.sum_le_sum fun k _ => s.L31_count q hq k T
    _ = (s.L31_R q j).card * (K * q) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * (K * q) := Nat.mul_le_mul_right _
        (le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (L31_Bd_card j))
theorem L31_deg' (q : ℕ) (hq : 1 ≤ q) (j : Fin I.n) (T : Finset (Fin I.n))
    (inst : DecidablePred (fun j' => ¬ Disjoint (s.L31_R q j) (s.L31_R q j'))) :
    (@Finset.filter _ (fun j' => ¬ Disjoint (s.L31_R q j) (s.L31_R q j')) inst T).card ≤ 2 * (K * q) := by
  convert s.L31_deg q hq j T
theorem L31_var_At (q : ℕ) (hq : 100 ≤ q) (S l : ℕ) (hl : l < q) (j : Fin I.n) (hj : P.IsGlobal j) :
    s.Eprod (fun ω => (s.L31_At q ω S l j - s.Eprod (fun ω => s.L31_At q ω S l j)) ^ 2) ≤
      2 * s.L31_ov q S j l := by
  have hq1 : 1 ≤ q := by omega
  have he : eta q ≤ 1 / 100 := by
    unfold eta; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (100:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hov := s.L31_ov_nonneg q S j l
  calc _ ≤ s.Eprod (fun ω => s.L31_At q ω S l j ^ 2) := s.L31_var_le_sq _
    _ ≤ s.Eprod (fun ω => s.L31_At q ω S l j) := s.L31_Eprod_mono fun ω _ => by
        have h0 := s.L31_At_nonneg q ω S l j
        have h1 := s.L31_At_le_one q hq1 ω S l hl j hj
        nlinarith
    _ ≤ (1 + 3 * eta q) * s.L31_ov q S j l := s.L31_EAt_le q hq S l hl j hj
    _ ≤ 2 * s.L31_ov q S j l := by nlinarith
theorem L31_var_Yt (q : ℕ) (hq : 100 ≤ q) (S l : ℕ) (hl : l < q) :
    s.Eprod (fun ω => (s.L31_Yt q ω S l - s.Eprod (fun ω => s.L31_Yt q ω S l)) ^ 2) ≤
      4 * K * q * s.L31_h q S := by
  have hq1 : 1 ≤ q := by omega
  unfold L31_Yt
  refine le_trans (s.L31_var_sum_le (L31_glob P) (fun j ω => s.L31_At q ω S l j)
    (fun j j' => ¬ Disjoint (s.L31_R q j) (s.L31_R q j')) (fun i j h hd => h hd.symm)
    (fun i _ j _ h => s.L31_At_cov q S l i j (not_not.1 h))) ?_
  calc _ ≤ ∑ j ∈ L31_glob P, (2 * s.L31_ov q S j l) * (2 * (K * q) : ℝ) :=
        Finset.sum_le_sum fun j hj => by
          have hjg : P.IsGlobal j := (Finset.mem_filter.1 hj).2
          refine mul_le_mul (s.L31_var_At q hq S l hl j hjg) ?_ (by positivity)
            (by linarith [s.L31_ov_nonneg q S j l])
          exact_mod_cast s.L31_deg' q hq1 j (L31_glob P) _
    _ = 4 * K * q * ∑ j ∈ L31_glob P, s.L31_ov q S j l := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [s.L31_sum_ov_j q S hq1 l hl]
theorem L31_EYt_ge (q : ℕ) (hq : 100 ≤ q) (S l : ℕ) (hl : l < q) :
    s.L31_h q S ≤ s.Eprod (fun ω => s.L31_Yt q ω S l) := by
  have hq1 : 1 ≤ q := by omega
  unfold L31_Yt
  rw [s.L31_Eprod_sum, ← s.L31_sum_ov_j q S hq1 l hl]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjg : P.IsGlobal j := (Finset.mem_filter.1 hj).2
  rw [← s.L31_EA q hq1 S l hl j hjg]
  exact s.L31_Eprod_mono fun ω _ => s.L31_A_le_At q ω S l j
theorem L31_EYt_sub (q : ℕ) (hq : 100 ≤ q) (S l : ℕ) (hl : l < q) :
    s.Eprod (fun ω => s.L31_Yt q ω S l - s.L31_Ysum q ω S l) ≤ 3 * eta q * s.L31_h q S := by
  have hq1 : 1 ≤ q := by omega
  unfold L31_Yt L31_Ysum
  simp_rw [← Finset.sum_sub_distrib]
  rw [s.L31_Eprod_sum, ← s.L31_sum_ov_j q S hq1 l hl, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjg : P.IsGlobal j := (Finset.mem_filter.1 hj).2
  rw [s.L31_Eprod_sub, s.L31_EA q hq1 S l hl j hjg]
  have := s.L31_EAt_le q hq S l hl j hjg
  linarith
noncomputable def L31_XB (q S l : ℕ) (B : Fin P.len) (C : Finset (Fin I.n)) : ℝ :=
  ∑ j, if P.IsInterior (B, j) ∧ j ∈ C ∧ P.sb B = S then s.L31_w q S j l else 0
theorem L31_Nsl_eq (q : ℕ) (ω : Tuple I P) (S l : ℕ) :
    s.L31_Nsl q ω S l = ∑ B, s.L31_XB q S l B (ω B) := by
  unfold L31_Nsl L31_XB L31_cand
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [and_assoc]
theorem L31_w_le_one (q S : ℕ) (hq : 1 ≤ q) (j : Fin I.n) (hj : P.IsGlobal j) (l : ℕ) (hl : l < q) :
    s.L31_w q S j l ≤ 1 := by
  unfold L31_w; split_ifs with h
  · exact zero_le_one
  · have hz : 0 < s.L31_zS j S := lt_of_le_of_ne (s.L31_zS_nonneg j S) (Ne.symm h)
    rw [div_le_one hz]; exact s.L31_ov_le q S hq j (by simp [L31_glob, hj]) l hl
theorem L31_wz (q S : ℕ) (hq : 1 ≤ q) (j : Fin I.n) (hj : P.IsGlobal j) (l : ℕ) (hl : l < q) :
    s.L31_w q S j l * s.L31_zS j S = s.L31_ov q S j l := by
  unfold L31_w; split_ifs with h
  · have h1 := s.L31_ov_le q S hq j (by simp [L31_glob, hj]) l hl
    have h2 := s.L31_ov_nonneg q S j l
    rw [h] at h1; linarith
  · field_simp
theorem L31_XB_nonneg (q S l : ℕ) (B : Fin P.len) (C : Finset (Fin I.n)) : 0 ≤ s.L31_XB q S l B C :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> [exact s.L31_w_nonneg q S j l; exact le_refl _]
theorem L31_XB_le (q S l : ℕ) (hq : 1 ≤ q) (hl : l < q) (B : Fin P.len) (C : Finset (Fin I.n))
    (hC : C ∈ P.configs K B) : s.L31_XB q S l B C ≤ K := by
  unfold L31_XB
  calc _ ≤ ∑ j, (if j ∈ C then (1:ℝ) else 0) := Finset.sum_le_sum fun j _ => by
        split_ifs with h1 h2
        · exact s.L31_w_le_one q S hq j h1.1.1 l hl
        · exact absurd h1.2.1 h2
        · norm_num
        · exact le_refl _
    _ = C.card := by rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ K := by have := (Finset.mem_filter.1 hC).2.1; exact_mod_cast this
theorem L31_E_XB (q S l : ℕ) (B : Fin P.len) :
    s.Eprod (fun ω => s.L31_XB q S l B (ω B)) =
      ∑ j, if P.IsInterior (B, j) ∧ P.sb B = S then s.L31_w q S j l * s.y j B else 0 := by
  rw [s.L31_Eprod_coord B (s.L31_XB q S l B)]
  unfold L31_XB y
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_filter]
  split_ifs with h
  · refine Finset.sum_congr rfl fun C _ => ?_
    by_cases hj : j ∈ C
    · simp [h.1, h.2, hj, mul_comm]
    · simp [hj]
  · refine Finset.sum_eq_zero fun C _ => ?_
    have : ¬ (P.IsInterior (B, j) ∧ j ∈ C ∧ P.sb B = S) := fun h' => h ⟨h'.1, h'.2.2⟩
    simp [this]
theorem L31_inner_zS (S : ℕ) (j : Fin I.n) (hj : P.IsGlobal j) :
    ∑ B : Fin P.len, (if P.IsInterior (B, j) ∧ P.sb B = S then s.y j B else 0) = s.L31_zS j S := by
  unfold L31_zS
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  unfold Partition.IsInterior
  by_cases h1 : P.sb B = S
  · by_cases h2 : (B : ℕ) ≠ P.BL j ∧ (B : ℕ) ≠ P.BR j
    · simp [h1, h2, hj]
    · simp only [h1, and_true, if_true]
      rw [if_neg (fun h => h2 h.2), if_neg h2]
  · simp [h1]
theorem L31_ENsl (q : ℕ) (hq : 1 ≤ q) (S l : ℕ) (hl : l < q) :
    s.Eprod (fun ω => s.L31_Nsl q ω S l) = s.L31_h q S := by
  simp_rw [s.L31_Nsl_eq]
  rw [s.L31_Eprod_sum]
  simp_rw [s.L31_E_XB]
  rw [Finset.sum_comm, ← s.L31_sum_ov_j q S hq l hl, L31_glob, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : P.IsGlobal j
  · rw [if_pos hj, ← s.L31_wz q S hq j hj l hl, ← s.L31_inner_zS S j hj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    split_ifs <;> simp
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun B _ => ?_
    have : ¬ (P.IsInterior (B, j) ∧ P.sb B = S) := fun h => hj h.1.1
    simp [this]
theorem L31_var_Nsl (q : ℕ) (hq : 1 ≤ q) (S l : ℕ) (hl : l < q) :
    s.Eprod (fun ω => (s.L31_Nsl q ω S l - s.Eprod (fun ω => s.L31_Nsl q ω S l)) ^ 2) ≤
      K * s.L31_h q S := by
  simp_rw [s.L31_Nsl_eq]
  refine le_trans (s.L31_var_sum_le Finset.univ (fun B ω => s.L31_XB q S l B (ω B))
    (fun i j => i = j) (fun i j h => h.symm)
    (fun i _ j _ h => s.L31_cov_zero _ _ (s.L31_Eprod_coord_pair i j h _ _))) ?_
  have hc : ∀ i : Fin P.len, ∀ (inst : DecidablePred (fun j : Fin P.len => i = j)),
      ((@Finset.filter _ (fun j => i = j) inst Finset.univ).card : ℝ) = 1 := by
    intro i inst; rw [Nat.cast_eq_one, Finset.card_eq_one]; exact ⟨i, by ext j; simp [eq_comm]⟩
  simp only [hc, mul_one]
  calc _ ≤ ∑ B, s.Eprod (fun ω => s.L31_XB q S l B (ω B) ^ 2) :=
        Finset.sum_le_sum fun B _ => s.L31_var_le_sq _
    _ ≤ ∑ B, s.Eprod (fun ω => K * s.L31_XB q S l B (ω B)) :=
        Finset.sum_le_sum fun B _ => s.L31_Eprod_mono fun ω hω => by
          have h0 := s.L31_XB_nonneg q S l B (ω B)
          have h1 := s.L31_XB_le q S l hq hl B (ω B) (Fintype.mem_piFinset.1 hω B)
          nlinarith
    _ = K * s.Eprod (fun ω => s.L31_Nsl q ω S l) := by
        simp_rw [s.L31_Eprod_smul, s.L31_Nsl_eq]; rw [s.L31_Eprod_sum, Finset.mul_sum]
    _ = _ := by rw [s.L31_ENsl q hq S l hl]
end ConfigSol
end CoordBoundaries.Throughput
open Classical
namespace CoordBoundaries.Throughput
namespace ConfigSol
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)
theorem L31_pt (Y Yt N c : ℝ) (hY : 0 ≤ Y) (hYt : Y ≤ Yt) (hN : 0 ≤ N) (hc : 0 ≤ c) :
    c - c * (if Yt < c then 1 else 0) - c * (if N < c then 1 else 0) - (Yt - Y) ≤ min Y N := by
  rw [le_min_iff]
  split_ifs with h1 h2 h2 <;> constructor <;> nlinarith
theorem L31_lin (c : ℝ) (U V D : Tuple I P → ℝ) :
    s.Eprod (fun ω => c - c * U ω - c * V ω - D ω) = c - c * s.Eprod U - c * s.Eprod V - s.Eprod D := by
  rw [s.L31_Eprod_sub, s.L31_Eprod_sub, s.L31_Eprod_sub, s.L31_Eprod_const, s.L31_Eprod_smul,
    s.L31_Eprod_smul]
theorem L31_E_min (q : ℕ) (hq : 100 ≤ q) (S l : ℕ) (hl : l + 1 < q) :
    (1 - 4 * eta q) * s.L31_h q S - 5 * K * (q : ℝ) ^ 3 ≤
      s.Eprod (fun ω => min (s.L31_Ysum q ω S (l + 1)) (s.L31_Nsl q ω S l)) := by
  have hq1 : 1 ≤ q := by omega
  have hl' : l < q := by omega
  have hh0 : 0 ≤ s.L31_h q S := s.L31_h_nonneg q S
  have hqpos : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1r : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have heta : eta q = 1 / (q:ℝ) := rfl
  have he0 : 0 ≤ eta q := by rw [heta]; positivity
  have he1 : eta q ≤ 1 := by rw [heta, div_le_one hqpos]; exact hq1r
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  set h := s.L31_h q S with hh
  set c := (1 - eta q) * h with hc
  have hc0 : 0 ≤ c := mul_nonneg (by linarith) hh0
  have hch : c ≤ h := by nlinarith
  have hpt := s.L31_Eprod_mono (f := fun ω => c - c * (if s.L31_Yt q ω S (l+1) < c then 1 else 0) -
      c * (if s.L31_Nsl q ω S l < c then 1 else 0) -
      (s.L31_Yt q ω S (l+1) - s.L31_Ysum q ω S (l+1)))
    (g := fun ω => min (s.L31_Ysum q ω S (l + 1)) (s.L31_Nsl q ω S l))
    (fun ω _ => L31_pt _ _ _ c (s.L31_Ysum_nonneg q ω S (l+1)) (s.L31_Y_le_Yt q ω S (l+1))
      (s.L31_Nsl_nonneg q ω S l) hc0)
  rw [s.L31_lin c (fun ω => if s.L31_Yt q ω S (l+1) < c then 1 else 0)
    (fun ω => if s.L31_Nsl q ω S l < c then 1 else 0)
    (fun ω => s.L31_Yt q ω S (l+1) - s.L31_Ysum q ω S (l+1))] at hpt
  have hD := s.L31_EYt_sub q hq S (l+1) hl
  have hI1 : 0 ≤ s.Eprod (fun ω => if s.L31_Yt q ω S (l+1) < c then 1 else 0) :=
    s.L31_Eprod_nonneg fun ω _ => by split_ifs <;> norm_num
  have hI2 : 0 ≤ s.Eprod (fun ω => if s.L31_Nsl q ω S l < c then 1 else 0) :=
    s.L31_Eprod_nonneg fun ω _ => by split_ifs <;> norm_num
  have hP1 : c * s.Eprod (fun ω => if s.L31_Yt q ω S (l+1) < c then 1 else 0) ≤ 4 * K * (q:ℝ) ^ 3 := by
    rcases eq_or_lt_of_le hh0 with h0 | hpos
    · rw [hc, ← h0, mul_zero, zero_mul]; positivity
    · have hb := le_trans (s.L31_cheb (fun ω => s.L31_Yt q ω S (l+1)) c
          (s.Eprod (fun ω => s.L31_Yt q ω S (l+1))) (eta q * h) (by rw [heta]; positivity)
          (by have := s.L31_EYt_ge q hq S (l+1) hl; rw [hc]; linarith))
        (div_le_div_of_nonneg_right (s.L31_var_Yt q hq S (l+1) hl) (sq_nonneg _))
      calc _ ≤ h * s.Eprod (fun ω => if s.L31_Yt q ω S (l+1) < c then 1 else 0) :=
            mul_le_mul_of_nonneg_right hch hI1
        _ ≤ h * (4 * K * q * h / (eta q * h) ^ 2) := mul_le_mul_of_nonneg_left hb hh0
        _ = 4 * K * (q:ℝ) ^ 3 := by rw [heta]; field_simp
  have hP2 : c * s.Eprod (fun ω => if s.L31_Nsl q ω S l < c then 1 else 0) ≤ K * (q:ℝ) ^ 2 := by
    rcases eq_or_lt_of_le hh0 with h0 | hpos
    · rw [hc, ← h0, mul_zero, zero_mul]; positivity
    · have hb := le_trans (s.L31_cheb (fun ω => s.L31_Nsl q ω S l) c
          (s.Eprod (fun ω => s.L31_Nsl q ω S l)) (eta q * h) (by rw [heta]; positivity)
          (by rw [s.L31_ENsl q hq1 S l hl', hc]; linarith))
        (div_le_div_of_nonneg_right (s.L31_var_Nsl q hq1 S l hl') (sq_nonneg _))
      calc _ ≤ h * s.Eprod (fun ω => if s.L31_Nsl q ω S l < c then 1 else 0) :=
            mul_le_mul_of_nonneg_right hch hI2
        _ ≤ h * (K * h / (eta q * h) ^ 2) := mul_le_mul_of_nonneg_left hb hh0
        _ = K * (q:ℝ) ^ 2 := by rw [heta]; field_simp
  have hq23 : K * (q:ℝ) ^ 2 ≤ K * (q:ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1r (by norm_num)) hK0
  have : (1 - 4 * eta q) * h - 5 * K * (q:ℝ) ^ 3 ≤ c - 4 * K * (q:ℝ) ^ 3 - K * (q:ℝ) ^ 3 - 3 * eta q * h := by
    rw [hc]; nlinarith
  linarith
theorem L31_sum_ZS : ∑ S ∈ Finset.univ.image P.sb, s.L31_ZS S = s.Z := by
  unfold L31_ZS Z
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => s.L31_sum_zS j
theorem L31_E_total (q : ℕ) (hq : 100 ≤ q) :
    (1 - 6 * eta q) * s.Z - 5 * (K : ℝ) * P.numSuper / eta q ^ 6 ≤
      s.Eprod (fun ω => ∑ j, ∑ σ, s.L31_f q ω j σ) := by
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1r : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have heta : eta q = 1 / (q:ℝ) := rfl
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  simp_rw [s.L31_total]
  rw [s.L31_Eprod_sum]
  have hS : ∀ S, (1 - 5 * eta q) * s.L31_ZS S - 5 * K * (q:ℝ) ^ 4 ≤
      s.Eprod (fun ω => ∑ l ∈ Finset.range (q - 1), min (s.L31_Ysum q ω S (l + 1)) (s.L31_Nsl q ω S l)) := by
    intro S
    rw [s.L31_Eprod_sum]
    refine le_trans ?_ (Finset.sum_le_sum fun l hl => s.L31_E_min q hq S l
      (by rw [Finset.mem_range] at hl; omega))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hq1, Nat.cast_one]
    have hZ := s.L31_ZS_nonneg S
    unfold L31_h
    rw [heta]
    have key : ((q:ℝ) - 1) * ((1 - 4 * (1 / (q:ℝ))) * (s.L31_ZS S / q) - 5 * K * (q:ℝ) ^ 3) -
        ((1 - 5 * (1 / (q:ℝ))) * s.L31_ZS S - 5 * K * (q:ℝ) ^ 4) =
        4 * s.L31_ZS S / (q:ℝ) ^ 2 + 5 * K * (q:ℝ) ^ 3 := by
      field_simp; ring
    have : 0 ≤ 4 * s.L31_ZS S / (q:ℝ) ^ 2 + 5 * K * (q:ℝ) ^ 3 := by positivity
    linarith
  refine le_trans ?_ (Finset.sum_le_sum fun S _ => hS S)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, s.L31_sum_ZS, Finset.sum_const, nsmul_eq_mul]
  have hZ : 0 ≤ s.Z := Finset.sum_nonneg fun j _ => s.L31_z_nonneg j
  have hn : (Finset.univ.image P.sb).card = P.numSuper := rfl
  rw [hn]
  have hN0 : (0:ℝ) ≤ P.numSuper := Nat.cast_nonneg _
  have h6 : 1 / eta q ^ 6 = (q:ℝ) ^ 6 := by rw [heta]; field_simp
  have h46 : (q:ℝ) ^ 4 ≤ (q:ℝ) ^ 6 := pow_le_pow_right₀ hq1r (by norm_num)
  have e1 : 5 * (K:ℝ) * P.numSuper / eta q ^ 6 = 5 * K * P.numSuper * (q:ℝ) ^ 6 := by
    rw [div_eq_mul_one_div, h6]
  rw [e1]
  have he0 : 0 ≤ eta q := by rw [heta]; positivity
  have hKN : 0 ≤ (K:ℝ) * P.numSuper := mul_nonneg hK0 hN0
  nlinarith [mul_le_mul_of_nonneg_left h46 hKN, mul_nonneg he0 hZ]
theorem L31_f_nonneg (q : ℕ) (ω : Tuple I P) (j : Fin I.n) (σ : Slot I P) : 0 ≤ s.L31_f q ω j σ := by
  unfold L31_f; split_ifs
  · exact Finset.sum_nonneg fun l _ => div_nonneg (mul_nonneg (s.L31_A_nonneg _ _ _ _ _)
      (s.L31_w_nonneg _ _ _ _)) (s.L31_M_nonneg _ _ _ _)
  · exact le_refl _
theorem L31_f_guard (q : ℕ) (ω : Tuple I P) (j : Fin I.n) (σ : Slot I P) (h : s.L31_f q ω j σ ≠ 0) :
    P.IsInterior σ ∧ P.IsGlobal j := by
  unfold L31_f at h; split_ifs at h with hc
  · exact ⟨hc.2.1, hc.1⟩
  · exact absurd rfl h
theorem L31_f_compat (q : ℕ) (hq : 1 ≤ q) (ω : Tuple I P) (hω : ω ∈ outcomes P K) (j : Fin I.n)
    (σ : Slot I P) (h : s.L31_f q ω j σ ≠ 0) : s.Compat ω j σ := by
  unfold L31_f at h
  split_ifs at h with hc
  · obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.mem_range] at hl
    have hA : s.L31_A q ω (P.sb σ.1) (l+1) j ≠ 0 := fun e => hne (by rw [e]; simp)
    have hw : s.L31_w q (P.sb σ.1) σ.2 l ≠ 0 := fun e => hne (by rw [e]; simp)
    have hov1 : 0 < s.L31_ov q (P.sb σ.1) j (l+1) := by
      have : s.L31_ov q (P.sb σ.1) j (l+1) ≠ 0 := by
        intro e; apply hA; unfold L31_A L31_cA; rw [e]; simp
      exact lt_of_le_of_ne (s.L31_ov_nonneg _ _ _ _) (Ne.symm this)
    have hov2 : 0 < s.L31_ov q (P.sb σ.1) σ.2 l := by
      have : s.L31_ov q (P.sb σ.1) σ.2 l ≠ 0 := by
        intro e; apply hw; unfold L31_w; rw [e]; simp
      exact lt_of_le_of_ne (s.L31_ov_nonneg _ _ _ _) (Ne.symm this)
    have hjg : j ∈ L31_glob P := by simp [L31_glob, hc.1]
    have hp := s.L31_order q (P.sb σ.1) j σ.2 hjg l hov1 hov2
    have hzS : s.L31_zS j (P.sb σ.1) ≠ 0 := by
      intro e; have := s.L31_ov_le q (P.sb σ.1) hq j hjg (l+1) (by omega); linarith
    have hwin := s.L31_glob_of_zS j (P.sb σ.1) hzS σ.1 rfl
    obtain ⟨i, u, he, -, -, hlo, hhi⟩ := s.L31_exec_of_mem ω hω σ.1 σ.2 hc.2.2
    refine ⟨i, u, by simpa using he, ?_⟩
    have h1 : (I.r j : ℝ) ≤ P.lo σ.1 := by exact_mod_cast hwin.1
    have h2 : (P.hi σ.1 : ℝ) ≤ I.d j := by exact_mod_cast hwin.2
    have h3 : (I.p j : ℝ) ≤ I.p σ.2 := by exact_mod_cast hp
    rw [max_eq_right (by linarith), le_min_iff]; constructor <;> linarith
  · exact absurd rfl h
theorem L31_f_job_le_one (q : ℕ) (hq : 1 ≤ q) (ω : Tuple I P) (j : Fin I.n) :
    ∑ σ, s.L31_f q ω j σ ≤ 1 := by
  by_cases hj : P.IsGlobal j
  · refine le_trans (s.L31_f_job_le q hq ω j hj) ?_
    have hz : (if s.Dabs j = 0 then 0 else s.z j / s.Dabs j) ≤ 1 := by
      split_ifs with hD
      · norm_num
      · have hD' : 0 < s.Dabs j := lt_of_le_of_ne (s.L31_D_nonneg' j) (Ne.symm hD)
        rw [div_le_one hD']; exact s.L31_z_le_D j hj
    have hz0 : 0 ≤ (if s.Dabs j = 0 then 0 else s.z j / s.Dabs j) := by
      split_ifs
      · exact le_refl _
      · exact div_nonneg (s.L31_z_nonneg j) (s.L31_D_nonneg' j)
    exact le_trans (mul_le_of_le_one_right hz0 (by split_ifs <;> norm_num)) hz
  · have : ∀ σ, s.L31_f q ω j σ = 0 := fun σ => by
      by_contra h; exact hj (s.L31_f_guard q ω j σ h).2
    simp [this]
theorem L31_f_frac (q : ℕ) (hq : 1 ≤ q) (ω : Tuple I P) (hω : ω ∈ outcomes P K) :
    s.IsFracMatching ω (s.L31_f q ω) :=
  ⟨s.L31_f_nonneg q ω, s.L31_f_compat q hq ω hω, s.L31_f_job_le_one q hq ω,
    s.L31_f_slot_le q hq ω⟩
theorem L31_union_frac (q : ℕ) (hq : 1 ≤ q) (ω : Tuple I P) (hω : ω ∈ outcomes P K) :
    s.IsFracMatching ω (fun j σ => s.L31_f q ω j σ + initFrac P ω j σ) := by
  refine ⟨fun j σ => add_nonneg (s.L31_f_nonneg q ω j σ) (L31_init_nonneg ω j σ), ?_, ?_, ?_⟩
  · intro j σ h
    simp only at h
    by_cases hf : s.L31_f q ω j σ = 0
    · rw [hf, zero_add] at h
      unfold initFrac at h
      split_ifs at h with hi
      · exact s.L31_init_compat ω hω j σ hi
      · exact absurd rfl h
    · exact s.L31_f_compat q hq ω hω j σ hf
  · intro j
    rw [Finset.sum_add_distrib]
    cases hi : initSlot P ω j with
    | none =>
      have : ∀ σ, initFrac P ω j σ = 0 := fun σ => by unfold initFrac; rw [hi]; simp
      simp only [this, Finset.sum_const_zero, add_zero]
      exact s.L31_f_job_le_one q hq ω j
    | some σ0 =>
      have hna := L31_init_not_absent ω j σ0 hi
      have hf0 : ∑ σ, s.L31_f q ω j σ ≤ 0 := by
        by_cases hj : P.IsGlobal j
        · have := s.L31_f_job_le q hq ω j hj
          rw [if_neg hna, mul_zero] at this; exact this
        · have : ∀ σ, s.L31_f q ω j σ = 0 := fun σ => by
            by_contra h; exact hj (s.L31_f_guard q ω j σ h).2
          simp [this]
      linarith [L31_init_sum_j ω j]
  · intro σ
    rw [Finset.sum_add_distrib]
    by_cases hσ : P.IsInterior σ
    · have : ∀ j, initFrac P ω j σ = 0 := fun j => by
        unfold initFrac; split_ifs with hi
        · exact absurd hσ (L31_init_not_interior ω j σ hi)
        · rfl
      simp only [this, Finset.sum_const_zero, add_zero]
      exact s.L31_f_slot_le q hq ω σ
    · have : ∀ j, s.L31_f q ω j σ = 0 := fun j => by
        by_contra h; exact hσ (s.L31_f_guard q ω j σ h).1
      simp only [this, Finset.sum_const_zero, zero_add]
      exact L31_init_sum_σ ω σ
end ConfigSol
end CoordBoundaries.Throughput
open Classical
open CoordBoundaries.Throughput in
theorem solution {I : Instance} (hI : I.Valid) {P : Partition I.T} {K Δ q : ℕ}
    (hq : 100 ≤ q) (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (s : ConfigSol I P K)
    (hD₁ : s.DenseBlocks Δ q) (hD₂ : s.DenseSuper q) :
    ∃ f : Tuple I P → Fin I.n → Slot I P → ℝ,
      (∀ ω ∈ outcomes P K,
        s.IsFracMatching ω (f ω) ∧
        (∀ j σ, f ω j σ ≠ 0 → P.IsInterior σ ∧ P.IsGlobal j) ∧
        (∀ j, P.IsGlobal j →
          ∑ σ, f ω j σ ≤ (if s.Dabs j = 0 then 0 else s.z j / s.Dabs j) *
            (if P.AbsentBoth ω j then 1 else 0)) ∧
        s.IsFracMatching ω (fun j σ => f ω j σ + initFrac P ω j σ)) ∧
      (1 - 6 * eta q) * s.Z - 5 * (K : ℝ) * P.numSuper / eta q ^ 6 ≤
        s.Eprod (fun ω => ∑ j, ∑ σ, f ω j σ) := by
  have hq1 : 1 ≤ q := by omega
  refine ⟨fun ω => s.L31_f q ω, fun ω hω => ⟨s.L31_f_frac q hq1 ω hω, s.L31_f_guard q ω,
    fun j hj => s.L31_f_job_le q hq1 ω j hj, s.L31_union_frac q hq1 ω hω⟩, s.L31_E_total q hq⟩
