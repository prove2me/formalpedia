-- Prove2me | solution 1 for SmallBufferQueues.good_period_potential_decrease
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:01:16.851673+00:00
-- url     : https://prove2.me/submissions/48adb98b-02e2-4c62-9c0b-820b378bd176

import Theorems.hex_12.hex_b6.Thm_SmallBufferQueues_busy_period_packet_decrease
import Theorems.hex_58.hex_af.Thm_SmallBufferQueues_idle_server_queue_bound

open SmallBufferQueues Classical MeasureTheory Filter

private lemma clip_eq (q b : ℕ) : ((q-b : ℕ) : ℝ) = max ((q:ℝ)-b) 0 := by
  rcases le_total b q with h|h
  · rw [Nat.cast_sub h,max_eq_left]; exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right]; exact sub_nonpos.mpr (by exact_mod_cast h)

theorem solution {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m)
    (hcap : ∑ i, S.lam i < (1/3)*∑ j, S.mu j) (hlam : ∀ i, S.lam i < 1/2) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ∀ᶠ T : ℕ in atTop, ∃ (b : Fin n → ℕ) (β : ℝ), 0 < β ∧
      ∀ (s : ℕ) (ω : ℕ → Noise n m),
        let X := fun t => ((∑ i, ((traj S π x ω t).queue i - b i) : ℕ) : ℝ)
        goodPeriod S π x s T δ ω → β ≤ X s → X (s+T) - X s ≤ -(ρ*T) := by
  let L := ∑ i, S.lam i
  let M := ∑ j, S.mu j
  let G := M/2-3*L/2
  have hG : 0 < G := by dsimp [G,M,L]; linarith
  let H := G / (3*n+m+3)
  have hH : 0 < H := by dsimp [H]; positivity
  let F : Finset ℝ := insert H (Finset.univ.image fun i => (1/2-S.lam i)/3)
  have hF : H ∈ F := Finset.mem_insert_self ..
  let δ := F.min' ⟨H,hF⟩
  have hδ : 0 < δ := by
    have hm : δ ∈ F := F.min'_mem _
    rcases Finset.mem_insert.mp hm with h|h
    · rwa [h]
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      rw [← hi]; linarith [hlam i]
  have hδG : δ*(3*n+m+3) ≤ G := (le_div_iff₀ (by positivity)).mp (F.min'_le _ hF)
  have hδi (i : Fin n) : 3*δ ≤ 1/2-S.lam i := by
    have h : δ ≤ (1/2-S.lam i)/3 := F.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    linarith
  refine ⟨δ,δ,hδ,hδ,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (((m:ℝ)+n)/δ)
  filter_upwards [eventually_ge_atTop N] with T hT
  have hmn : (m:ℝ)+n ≤ δ*T := by
    have hNt : (N:ℝ) ≤ T := by exact_mod_cast hT
    linarith [(div_lt_iff₀ hδ).mp (hN.trans_le hNt)]
  let b := fun i => ⌈(S.lam i/2+2*δ)*T⌉₊
  have blo i : (S.lam i/2+2*δ)*T ≤ b i := Nat.le_ceil _
  have bhi i : (b i : ℝ) ≤ (S.lam i/2+2*δ)*T+1 := by
    have := S.lam_nonneg i
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (S.lam i/2+2*δ)*T)).le
  refine ⟨b,n*(δ*T)+1,by positivity,?_⟩
  intro s ω
  let q := fun t i => (traj S π x ω t).queue i
  let E := fun t i => ((q t i-b i : ℕ) : ℝ)
  let P := fun t => ((traj S π x ω t).packets : ℝ)
  dsimp only
  push_cast only [Nat.cast_sum]
  change goodPeriod S π x s T δ ω → _ ≤ ∑ i, E s i → (∑ i, E (s+T) i) - ∑ i, E s i ≤ _
  intro hg hbig
  by_cases hall : ∀ j, (T:ℝ)/2 ≤ ((Finset.range T).filter fun u =>
      busy S (traj S π x ω (s+u)) (ω (s+u)) (choices S π ω (s+u)) j).card
  · have hb := busy_period_packet_decrease S π x ω s T δ hg hall
    change P (s+T) - P s ≤ _ at hb
    have hbnd : ∑ i, (b i : ℝ) ≤ (L/2+2*n*δ)*T+n := by
      have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => bhi i
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
      dsimp [L]; linarith
    have hup t : ∑ i, E t i ≤ P t := by
      have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => Nat.sub_le (q t i) (b i)
      have h' : (∑ i, (q t i-b i)) ≤ (traj S π x ω t).packets := by
        unfold State.packets; exact h.trans (Nat.le_add_right _ _)
      dsimp [E,P]; exact_mod_cast h'
    have hlow : P s ≤ (∑ i, E s i) + (∑ i, (b i:ℝ)) + m := by
      have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => (show q s i ≤ (q s i-b i)+b i by omega)
      have hg' := Finset.sum_le_sum (s := Finset.univ) fun j _ => (show (if (traj S π x ω s).buf j then 1 else 0 : ℕ) ≤ 1 by split <;> decide)
      have hp : (traj S π x ω s).packets ≤ (∑ i, (q s i-b i)) + (∑ i, b i) + m := by
        simpa [State.packets,q,Finset.sum_add_distrib] using Nat.add_le_add h hg'
      dsimp [E,P]; exact_mod_cast hp
    push_cast at hb
    change P (s+T) - P s ≤ (L-M/2+(_+_)*δ)*T at hb
    dsimp [G] at hδG
    nlinarith [hup (s+T),mul_le_mul_of_nonneg_right hδG (Nat.cast_nonneg (α := ℝ) T)]
  · push_neg at hall
    obtain ⟨j,hj⟩ := hall
    have hq i := idle_server_queue_bound S π x ω s T δ hg j hj i
    have hle (i) : E (s+T) i ≤ max (E s i-δ*T) 0 := by
      simp only [E,clip_eq]
      apply max_le _ (le_max_right ..)
      have hq := hq i
      change (q (s+T) i:ℝ) ≤ _ at hq
      rcases le_max_iff.mp hq with h|h
      · have h' : (1/2-S.lam i-2*δ)*T ≥ δ*T :=
          mul_le_mul_of_nonneg_right (by linarith [hδi i]) (by positivity)
        exact le_trans (by linarith [le_max_left ((q s i:ℝ)-b i) 0]) (le_max_left ..)
      · exact le_trans (by linarith [blo i]) (le_max_right ..)
    have hex : ∃ i, δ*T ≤ E s i := by
      by_contra! h
      have h' := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).le
      simp at h'
      linarith
    obtain ⟨i,hi⟩ := hex
    have hone := hle i
    rw [max_eq_left (sub_nonneg.mpr hi)] at hone
    have hnn l (_ : l ∈ Finset.univ) : 0 ≤ E s l - E (s+T) l := by
      have h := hle l
      rcases le_max_iff.mp h with h|h
      · nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) T)]
      · have : 0 ≤ E s l := Nat.cast_nonneg _; linarith
    have h := Finset.single_le_sum hnn (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib] at h
    linarith
