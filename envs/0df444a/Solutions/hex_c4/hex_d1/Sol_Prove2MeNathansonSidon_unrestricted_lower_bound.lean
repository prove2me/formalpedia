-- Prove2me | solution 1 for Prove2MeNathansonSidon.unrestricted_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:30:22.680478+00:00
-- url     : https://prove2.me/submissions/7278a2b9-89ed-496b-a73c-7d54c6a16ea0

import Definitions.hex_5c.hex_b5.Def_Prove2MeNathansonSidon

open Prove2MeNathansonSidon
open scoped BigOperators

namespace M165

theorem inj_aux (D : ℤ) (W v : ℕ → ℤ) (n : ℕ)
    (hW : ∀ k < n, D * ∑ j ∈ Finset.range k, W j < W k)
    (hv : ∀ j < n, W j ∣ v j ∧ |v j| ≤ D * W j)
    (hs : ∑ j ∈ Finset.range n, v j = 0) : ∀ j < n, v j = 0 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    have hb : |∑ j ∈ Finset.range n, v j| ≤ D * ∑ j ∈ Finset.range n, W j := by
      calc |∑ j ∈ Finset.range n, v j| ≤ ∑ j ∈ Finset.range n, |v j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range n, D * W j :=
            Finset.sum_le_sum (fun j hj => (hv j (by simp at hj; omega)).2)
        _ = _ := by rw [Finset.mul_sum]
    rw [Finset.sum_range_succ] at hs
    have hvn : v n = 0 := by
      have h1 : |v n| < W n := by
        have : v n = - ∑ j ∈ Finset.range n, v j := by linarith
        rw [this, abs_neg]; exact lt_of_le_of_lt hb (hW n (by omega))
      exact Int.eq_zero_of_abs_lt_dvd (hv n (by omega)).1 h1
    have hs' : ∑ j ∈ Finset.range n, v j = 0 := by rw [hvn] at hs; simpa using hs
    have ih' := ih (fun k hk => hW k (by omega)) (fun j hj => hv j (by omega)) hs'
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact ih' j h
    · subst h; exact hvn

def S (g : ℕ → ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => S g r k + g k * (r * S g r k / g k + 1)

def bb (g : ℕ → ℕ) (r k : ℕ) : ℕ := r * S g r k / g k + 1

theorem S_succ (g : ℕ → ℕ) (r k : ℕ) : S g r (k+1) = S g r k + g k * bb g r k := rfl

theorem S_eq_sum (g : ℕ → ℕ) (r : ℕ) : ∀ k, S g r k = ∑ j ∈ Finset.range k, g j * bb g r j
  | 0 => rfl
  | k+1 => by rw [S_succ, Finset.sum_range_succ, S_eq_sum g r k]

theorem W_gt (g : ℕ → ℕ) (r k : ℕ) (hg : 0 < g k) : r * S g r k < g k * bb g r k :=
  Nat.lt_mul_div_succ _ hg

theorem W_le (g : ℕ → ℕ) (r k : ℕ) : g k * bb g r k ≤ r * S g r k + g k := by
  unfold bb; rw [mul_add, mul_one]
  have := Nat.mul_div_le (r * S g r k) (g k); omega

theorem S_bound (g : ℕ → ℕ) (r B : ℕ) (hgB : ∀ k, g k ≤ B) :
    ∀ k, r * S g r (k+1) + B ≤ (r+1)^k * (r * g 0 + B)
  | 0 => by simp [S]
  | k+1 => by
    have ih := S_bound g r B hgB k
    have h1 := W_le g r (k+1)
    have h2 := hgB (k+1)
    rw [S_succ]
    calc r * (S g r (k + 1) + g (k + 1) * bb g r (k + 1)) + B
        ≤ r * (S g r (k + 1) + (r * S g r (k+1) + B)) + B := by gcongr; omega
      _ = (r+1) * (r * S g r (k+1) + B) := by ring
      _ ≤ (r+1) * ((r+1)^k * (r * g 0 + B)) := by gcongr
      _ = _ := by ring

theorem construct {h : ℕ} (hh : 2 ≤ h) (c : Fin h → ℤ) (hnz : ∀ i, c i ≠ 0)
    (σ : Fin h ≃ Fin h) (B r N : ℕ) (hmax : ∀ i, (c i).natAbs ≤ B)
    (hB : (c (σ ⟨h-1, by omega⟩)).natAbs = B) (hr : B ≤ r)
    (hN : (r+1)^(h-1) * ((r+1) * (c (σ ⟨0, by omega⟩)).natAbs + B) ≤ N * B) :
    r + 1 ≤ maxSize c N := by
  set τ : ℕ → Fin h := fun j => σ ⟨j % h, Nat.mod_lt _ (by omega)⟩ with hτ
  have hτσ : ∀ j : Fin h, τ j.val = σ j := by
    intro j; simp only [hτ]; congr 1; ext; simp [Nat.mod_eq_of_lt j.isLt]
  set g : ℕ → ℕ := fun j => (c (τ j)).natAbs with hg
  have gpos : ∀ j, 0 < g j := fun j => Int.natAbs_pos.mpr (hnz _)
  have gB : ∀ j, g j ≤ B := fun j => hmax _
  have g0 : g 0 = (c (σ ⟨0, by omega⟩)).natAbs := by
    have := hτσ ⟨0, by omega⟩; simp only [hg]; rw [← this]
  have gp : g (h-1) = B := by
    have := hτσ ⟨h-1, by omega⟩; simp only [hg]; rw [← hB, ← this]
  set a := (c (σ ⟨0, by omega⟩)).natAbs with ha
  set pos : Fin h → ℕ := fun i => (σ.symm i).val with hpos
  have hτpos : ∀ i, τ (pos i) = i := by intro i; simp only [hpos]; rw [hτσ]; simp
  have hpos_lt : ∀ i, pos i < h := fun i => (σ.symm i).isLt
  -- bound on b at top
  have bpos : ∀ k, 1 ≤ bb g r k := fun k => by unfold bb; exact Nat.le_add_left _ _
  have htop : bb g r (h-1) * r + 1 ≤ N := by
    have hS := S_bound g r B gB (h-2)
    have e : h - 2 + 1 = h - 1 := by omega
    rw [e, g0] at hS
    have hW := W_le g r (h-1)
    rw [gp] at hW
    have hBpos : 0 < B := gp ▸ gpos _
    have hx : 1 ≤ (r+1)^(h-2) := Nat.one_le_pow _ _ (by omega)
    have e2 : (r+1)^(h-1) = (r+1)^(h-2) * (r+1) := by rw [← pow_succ]; congr 1; omega
    rw [e2] at hN
    have key : B * (bb g r (h-1) * r + 1) ≤ B * N := by
      calc B * (bb g r (h-1) * r + 1) = (B * bb g r (h-1)) * r + B := by ring
        _ ≤ (r * S g r (h-1) + B) * r + B := by gcongr
        _ ≤ ((r+1)^(h-2) * (r * a + B)) * r + B := by gcongr
        _ ≤ (r+1)^(h-2) * (r+1) * ((r+1) * a + B) := by
          set X := (r+1)^(h-2)
          have h1 : B ≤ X * B := Nat.le_mul_of_pos_left _ hx
          have h2 : 0 ≤ X * (2*r+1) * a := Nat.zero_le _
          nlinarith [h1, h2]
        _ ≤ N * B := hN
        _ = B * N := by ring
    exact Nat.le_of_mul_le_mul_left key hBpos
  have hall : ∀ k < h, bb g r k * r + 1 ≤ N := by
    intro k hk
    by_cases hk' : k = h - 1
    · rw [hk']; exact htop
    · have h1 : g k * bb g r k ≤ S g r (h-1) := by
        rw [S_eq_sum]
        exact Finset.single_le_sum (f := fun j => g j * bb g r j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      have h2 := W_gt g r (h-1) (gpos _)
      rw [gp] at h2
      have h3 : bb g r k ≤ g k * bb g r k := Nat.le_mul_of_pos_left _ (gpos k)
      have h4 : B * S g r (h-1) ≤ r * S g r (h-1) := Nat.mul_le_mul_right _ hr
      have h5 : S g r (h-1) < bb g r (h-1) := by
        by_contra hcon; push Not at hcon
        have := Nat.mul_le_mul_left B hcon; omega
      have : bb g r k ≤ bb g r (h-1) := by omega
      have := Nat.mul_le_mul_right r this
      omega
  -- the system
  let A : Fin h → Finset ℕ := fun i =>
    (Finset.range (r+1)).image (fun t => 1 + bb g r (pos i) * t)
  have hsys : IsSystem c N (r+1) A := by
    refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      simp only [A, Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      have := hall (pos i) (hpos_lt i)
      have : bb g r (pos i) * t ≤ bb g r (pos i) * r := Nat.mul_le_mul_left _ (by omega)
      simp only [Finset.mem_Icc]; constructor <;> nlinarith
    · rw [Finset.card_image_of_injective]
      · simp
      · intro t1 t2 ht
        have := bpos (pos i)
        simp only at ht
        exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel ht)
    · intro x hx y hy hxy
      simp only [Set.mem_ofPred_eq] at hx hy hxy
      have hx' : ∀ i, ∃ t, t ≤ r ∧ x i = 1 + bb g r (pos i) * t := by
        intro i; have := hx i
        simp only [A, Finset.mem_image, Finset.mem_range] at this
        obtain ⟨t, ht, e⟩ := this; exact ⟨t, by omega, e.symm⟩
      have hy' : ∀ i, ∃ t, t ≤ r ∧ y i = 1 + bb g r (pos i) * t := by
        intro i; have := hy i
        simp only [A, Finset.mem_image, Finset.mem_range] at this
        obtain ⟨t, ht, e⟩ := this; exact ⟨t, by omega, e.symm⟩
      have key := inj_aux (r : ℤ) (fun j => ((g j * bb g r j : ℕ) : ℤ))
        (fun j => c (τ j) * ((x (τ j) : ℤ) - y (τ j))) h ?_ ?_ ?_
      · funext i
        have := key (pos i) (hpos_lt i)
        simp only [hτpos] at this
        rcases mul_eq_zero.mp this with h0 | h0
        · exact absurd h0 (hnz i)
        · omega
      · intro k hk
        have := W_gt g r k (gpos k)
        rw [S_eq_sum] at this
        exact_mod_cast this
      · intro j hj
        obtain ⟨t, ht, ex⟩ := hx' (τ j)
        obtain ⟨t', ht', ey⟩ := hy' (τ j)
        have hp : pos (τ j) = j := by
          have := hτσ ⟨j, hj⟩; simp only at this; simp [hpos, this]
        rw [hp] at ex ey
        rw [ex, ey]
        have e1 : ((1 + bb g r j * t : ℕ) : ℤ) - ((1 + bb g r j * t' : ℕ) : ℤ)
            = (bb g r j : ℤ) * ((t : ℤ) - t') := by push_cast; ring
        rw [e1]
        constructor
        · push_cast
          exact mul_dvd_mul (Int.natAbs_dvd.mpr dvd_rfl) (dvd_mul_right _ _)
        · rw [abs_mul, abs_mul]
          have : |(t : ℤ) - t'| ≤ r := by rw [abs_le]; constructor <;> omega
          have e3 : |c (τ j)| = (g j : ℤ) := by simp [hg]
          rw [e3, abs_of_nonneg (by positivity : (0:ℤ) ≤ bb g r j)]
          push_cast
          have : (0:ℤ) ≤ (g j : ℤ) * bb g r j := by positivity
          nlinarith
      · rw [← Fin.sum_univ_eq_sum_range (fun j => c (τ j) * ((x (τ j) : ℤ) - y (τ j)))]
        simp only [hτσ]
        rw [Equiv.sum_comp σ (fun i => c i * ((x i : ℤ) - y i))]
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [hxy]; ring
  have hbdd : BddAbove {q : ℕ | ∃ A, IsSystem c N q A} := by
    refine ⟨N, fun q ⟨A, hA⟩ => ?_⟩
    have ⟨h1, h2⟩ := hA.1 ⟨0, by omega⟩
    have := Finset.card_le_card h1
    simp at this; omega
  exact le_csSup hbdd ⟨A, hsys⟩


theorem upper {h : ℕ} (hh : 1 ≤ h) (c : Fin h → ℤ) (N : ℕ) :
    (maxSize c N)^h ≤ 2 * (∑ i, (c i).natAbs) * N + 1 := by
  have hbdd : BddAbove {q : ℕ | ∃ A, IsSystem c N q A} := by
    refine ⟨N, fun q ⟨A, hA⟩ => ?_⟩
    have ⟨h1, h2⟩ := hA.1 ⟨0, by omega⟩
    have := Finset.card_le_card h1
    simp at this; omega
  have hne : ({q : ℕ | ∃ A, IsSystem c N q A}).Nonempty := by
    refine ⟨0, fun _ => ∅, fun i => ⟨by simp, by simp⟩, ?_⟩
    intro x hx; exact absurd (hx ⟨0, by omega⟩) (by simp)
  obtain ⟨A, hA⟩ := Nat.sSup_mem hne hbdd
  change IsSystem c N (maxSize c N) A at hA
  set s := maxSize c N
  set K : ℕ := ∑ i, (c i).natAbs
  have hcard : (Fintype.piFinset A).card = s^h := by
    rw [Fintype.card_piFinset]; simp [(hA.1 _).2]
  have hle := Finset.card_le_card_of_injOn (s := Fintype.piFinset A)
    (t := Finset.Icc (-((K:ℤ) * N)) ((K:ℤ) * N))
    (fun x : Fin h → ℕ => ∑ i, c i * (x i : ℤ)) ?_ ?_
  · rw [hcard, Int.card_Icc] at hle
    have : ((K:ℤ) * N + 1 - -((K:ℤ) * N)).toNat = 2 * K * N + 1 := by
      have : ((K:ℤ) * N + 1 - -((K:ℤ) * N)) = ((2 * K * N + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    omega
  · intro x hx
    simp only [Finset.coe_Icc, Set.mem_Icc]
    simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, Finset.mem_coe, true_implies] at hx
    have hb : |∑ i, c i * (x i : ℤ)| ≤ (K:ℤ) * N := by
      calc |∑ i, c i * (x i : ℤ)| ≤ ∑ i, |c i * (x i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ((c i).natAbs : ℤ) * N := by
          apply Finset.sum_le_sum; intro i _
          rw [abs_mul, Int.abs_eq_natAbs]
          have := (Finset.mem_Icc.mp ((hA.1 i).1 (hx i))).2
          gcongr
          rw [abs_of_nonneg (by positivity)]; exact_mod_cast this
        _ = (K:ℤ) * N := by simp [K, Finset.sum_mul]
    exact abs_le.mp hb
  · intro x hx y hy hxy
    apply hA.2 _ _ hxy
    · simpa using hx
    · simpa using hy


theorem asymp (h : ℕ) (hh : 2 ≤ h) (F : ℕ → ℕ) (a B K : ℕ) (ha : 0 < a) (hB : 0 < B)
    (Hc : ∀ r N, B ≤ r → (r+1)^(h-1)*((r+1)*a + B) ≤ N*B → r+1 ≤ F N)
    (Hup : ∀ N, (F N)^h ≤ 2*K*N+1) :
    Filter.liminf (fun N : ℕ => (F N : ℝ) / (N : ℝ) ^ (1/(h : ℝ))) Filter.atTop ≥
      ((B : ℝ) / a) ^ (1/(h : ℝ)) := by
  set f := fun N : ℕ => (F N : ℝ) / (N : ℝ) ^ (1/(h : ℝ)) with hfdef
  have hh0 : (h : ℕ) ≠ 0 := by omega
  have hinv : (1/(h:ℝ)) = ((h:ℕ):ℝ)⁻¹ := one_div _
  have hpos : (0:ℝ) < 1/(h:ℝ) := by positivity
  have hf0 : ∀ N, 0 ≤ f N := fun N => by simp only [hfdef]; positivity
  have hbound : ∀ N, f N ≤ ((2*K+1 : ℕ) : ℝ)^(1/(h:ℝ)) := by
    intro N
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · simp only [hfdef, h0, Nat.cast_zero, Real.zero_rpow hpos.ne', div_zero]; positivity
    · simp only [hfdef]
      have hx : 0 < (N:ℝ)^(1/(h:ℝ)) := by positivity
      rw [div_le_iff₀ hx, ← Real.mul_rpow (by positivity) (by positivity)]
      have e : (F N : ℝ) = (((F N : ℝ))^h)^(1/(h:ℝ)) := by
        rw [hinv, Real.pow_rpow_inv_natCast (by positivity) hh0]
      rw [e]
      apply Real.rpow_le_rpow (by positivity) _ hpos.le
      have := Hup N
      have h2 : 2*K*N+1 ≤ (2*K+1)*N := by nlinarith
      exact_mod_cast this.trans h2
  have cobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop f :=
    Filter.IsBoundedUnder.isCoboundedUnder_ge (Filter.isBoundedUnder_of ⟨_, hbound⟩)
  show ((B : ℝ) / a) ^ (1/(h : ℝ)) ≤ Filter.liminf f Filter.atTop
  apply le_of_forall_lt_imp_le_of_dense
  intro t ht
  by_cases ht0 : t ≤ 0
  · exact Filter.le_liminf_of_le cobdd (Filter.Eventually.of_forall fun N => ht0.trans (hf0 N))
  push Not at ht0
  obtain ⟨γ, htγ, hγL⟩ := exists_between ht
  have hγ : 0 < γ := ht0.trans htγ
  have hγh : γ^h < (B:ℝ)/a := by
    have := pow_lt_pow_left₀ hγL hγ.le hh0
    rwa [hinv, Real.rpow_inv_natCast_pow (by positivity) hh0] at this
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  set δ := (B:ℝ) - γ^h * a with hδ
  have hδpos : 0 < δ := by
    have := (lt_div_iff₀ ha').mp hγh; simp only [hδ]; linarith
  set X := max (max 1 (((B:ℝ)+1)/γ)) (max (γ^(h-1)*B/δ) (1/(γ-t)))
  have htend : Filter.Tendsto (fun N : ℕ => (N:ℝ)^(1/(h:ℝ))) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  apply Filter.le_liminf_of_le cobdd
  filter_upwards [htend.eventually_ge_atTop X] with N hN
  set x := (N:ℝ)^(1/(h:ℝ)) with hx
  have hX1 : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hX2 : ((B:ℝ)+1)/γ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hX3 : γ^(h-1)*B/δ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hX4 : 1/(γ-t) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hxpos : 0 < x := by linarith
  have hNx : (N:ℝ) = x^h := by
    rw [hx, hinv, Real.rpow_inv_natCast_pow (by positivity) hh0]
  set q := ⌊γ * x⌋₊ with hq
  have hq1 : (q:ℝ) ≤ γ * x := Nat.floor_le (by positivity)
  have hq2 : γ * x - 1 < q := Nat.sub_one_lt_floor _
  have hqB : B + 1 ≤ q := by
    apply Nat.le_floor
    have := (div_le_iff₀ hγ).mp hX2
    push_cast; linarith
  obtain ⟨k, hk⟩ : ∃ k, h = k + 1 := ⟨h-1, by omega⟩
  have hk1 : h - 1 = k := by omega
  have hcond : q^(h-1) * (q*a + B) ≤ N * B := by
    rw [hk1]
    have : ((q^k * (q*a + B) : ℕ) : ℝ) ≤ ((N * B : ℕ) : ℝ) := by
      push_cast
      rw [hNx, hk]
      have hX3' : γ^k * B ≤ x * δ := by
        rw [hk1] at hX3; exact (div_le_iff₀ hδpos).mp hX3
      have e1 : (q:ℝ)^k * (q*a + B) ≤ (γ*x)^k * (γ*x*a + B) := by gcongr
      have e2 : (γ*x)^k * (γ*x*a + B) = x^k * (γ^(k+1) * a * x + γ^k * B) := by ring
      have e3 : γ^(k+1) * a * x + γ^k * B ≤ x * B := by
        rw [hk] at hδ; rw [hδ] at hX3'; nlinarith
      calc (q:ℝ)^k * (q*a + B) ≤ x^k * (γ^(k+1) * a * x + γ^k * B) := e1.trans e2.le
        _ ≤ x^k * (x * B) := by gcongr
        _ = x^(k+1) * B := by ring
    exact_mod_cast this
  have hFq : q ≤ F N := by
    have := Hc (q-1) N (by omega) (by
      have e : q - 1 + 1 = q := by omega
      rw [e]; exact hcond)
    omega
  have hFq' : (q:ℝ) ≤ F N := by exact_mod_cast hFq
  show t ≤ (F N : ℝ) / x
  rw [le_div_iff₀ hxpos]
  have h4 : 1 ≤ (γ - t) * x := by
    have := (div_le_iff₀ (by linarith : 0 < γ - t)).mp hX4; linarith
  nlinarith

end M165

open M165 in
theorem solution (h : ℕ) (_hh : 2 ≤ h) (c : Fin h → ℤ) (_hnz : ∀ i, c i ≠ 0) :
    Filter.liminf (fun N : ℕ => (maxSize c N : ℝ) / (N : ℝ) ^ (1/(h : ℝ))) Filter.atTop ≥
      ((sSup (Set.range fun i => ((c i).natAbs : ℝ))) /
        (sInf (Set.range fun i => ((c i).natAbs : ℝ)))) ^ (1/(h : ℝ)) := by
  set R := Set.range fun i => ((c i).natAbs : ℝ) with hR
  have hne : R.Nonempty := ⟨_, ⟨⟨0, by omega⟩, rfl⟩⟩
  have hfin : R.Finite := Set.finite_range _
  obtain ⟨i1, hi1⟩ := hne.csSup_mem hfin
  obtain ⟨i0, hi0⟩ := hne.csInf_mem hfin
  simp only at hi1 hi0
  have hmax : ∀ i, (c i).natAbs ≤ (c i1).natAbs := by
    intro i
    have := le_csSup hfin.bddAbove (⟨i, rfl⟩ : ((c i).natAbs : ℝ) ∈ R)
    rw [← hi1] at this; exact_mod_cast this
  have hmin : ∀ i, (c i0).natAbs ≤ (c i).natAbs := by
    intro i
    have := csInf_le hfin.bddBelow (⟨i, rfl⟩ : ((c i).natAbs : ℝ) ∈ R)
    rw [← hi0] at this; exact_mod_cast this
  obtain ⟨j0, hj0, hj0a⟩ : ∃ j0, j0 ≠ i1 ∧ (c j0).natAbs = (c i0).natAbs := by
    by_cases he : i0 = i1
    · let j : Fin h := if i1 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
      refine ⟨j, ?_, ?_⟩
      · simp only [j]; split_ifs with hc
        · rw [hc]; simp [Fin.ext_iff]
        · exact Ne.symm hc
      · apply le_antisymm _ (hmin j)
        rw [he]; exact hmax j
    · exact ⟨i0, he, rfl⟩
  set z := Equiv.swap (⟨0, by omega⟩ : Fin h) j0 i1 with hz
  set σ : Fin h ≃ Fin h := (Equiv.swap (⟨h-1, by omega⟩ : Fin h) z).trans
    (Equiv.swap (⟨0, by omega⟩ : Fin h) j0) with hσ
  have hz0 : z ≠ ⟨0, by omega⟩ := by
    intro hc
    have : Equiv.swap (⟨0, by omega⟩ : Fin h) j0 z = j0 := by rw [hc]; simp
    rw [hz, Equiv.swap_apply_self] at this
    exact hj0 this.symm
  have hσtop : σ ⟨h-1, by omega⟩ = i1 := by
    simp only [hσ, Equiv.trans_apply, Equiv.swap_apply_left, hz, Equiv.swap_apply_self]
  have hσ0 : σ ⟨0, by omega⟩ = j0 := by
    simp only [hσ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (Ne.symm hz0)]
    simp
  have ha : 0 < (c j0).natAbs := Int.natAbs_pos.mpr (_hnz _)
  have hB : 0 < (c i1).natAbs := Int.natAbs_pos.mpr (_hnz _)
  have key := asymp h _hh (maxSize c) (c j0).natAbs (c i1).natAbs (∑ i, (c i).natAbs) ha hB
    (fun r N hr hN => construct _hh c _hnz σ (c i1).natAbs r N hmax (by rw [hσtop]) hr
      (by rw [hσ0]; exact hN))
    (fun N => upper (by omega) c N)
  rw [← hi1, ← hi0, ← hj0a]
  exact key
