-- Prove2me | solution 1 for AutobidInapprox.approx_equilibrium_near_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:07:16.369246+00:00
-- url     : https://prove2.me/submissions/03754aad-42ee-4217-bab3-a36dca8ffa3b

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical Filter Topology
open AutobidInapprox

namespace AEN

variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

theorem continuous_fold_max (j : S) (s : Finset N) :
    Continuous (fun m : N → ℝ => s.fold max 0 (fun i' => m i' * I.val i' j)) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact ((continuous_apply a).mul continuous_const).max ih

theorem continuous_ho (i : N) (j : S) : Continuous (fun m : N → ℝ => I.highestOther m i j) := by
  unfold Instance.highestOther Instance.bid
  exact continuous_fold_max I j _

theorem ho_nonneg (m : N → ℝ) (i : N) (j : S) : 0 ≤ I.highestOther m i j := by
  unfold Instance.highestOther
  exact (Finset.le_fold_max 0).2 (Or.inl le_rfl)

/-- Limits of approximate equilibria with vanishing slack are exact equilibria. -/
theorem limit_eq [Nonempty N] (hV : I.Valid) (hNR : I.NoReserve) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0)) (ms : ℕ → N → ℝ) (xs : ℕ → N → S → ℝ)
    (h : ∀ n, I.IsApproxEquilibrium (b n) (ms n) (xs n)) (m : N → ℝ) (x : N → S → ℝ)
    (hm : Tendsto ms atTop (𝓝 m)) (hx : Tendsto xs atTop (𝓝 x)) : I.IsEquilibrium m x := by
  have hmi : ∀ i, Tendsto (fun n => ms n i) atTop (𝓝 (m i)) := fun i => tendsto_pi_nhds.1 hm i
  have hxij : ∀ i j, Tendsto (fun n => xs n i j) atTop (𝓝 (x i j)) :=
    fun i j => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hx i) j
  have hho : ∀ i j, Tendsto (fun n => I.highestOther (ms n) i j) atTop
      (𝓝 (I.highestOther m i j)) := fun i j => ((continuous_ho I i j).tendsto m).comp hm
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j, max_self]
  have hprice : ∀ i j, I.price m i j = I.highestOther m i j := fun i j => by
    unfold Instance.price; rw [heff]; exact max_eq_right (ho_nonneg I m i j)
  have hbid : ∀ i j, Tendsto (fun n => I.bid (ms n) i j) atTop (𝓝 (I.bid m i j)) :=
    fun i j => (hmi i).mul tendsto_const_nhds
  have hV' : ∀ i, Tendsto (fun n => ∑ j, xs n i j * I.val i j) atTop
      (𝓝 (∑ j, x i j * I.val i j)) :=
    fun i => tendsto_finset_sum _ fun j _ => (hxij i j).mul tendsto_const_nhds
  have hP' : ∀ i, Tendsto (fun n => ∑ j, xs n i j * I.highestOther (ms n) i j) atTop
      (𝓝 (∑ j, x i j * I.highestOther m i j)) :=
    fun i => tendsto_finset_sum _ fun j _ => (hxij i j).mul (hho i j)
  have hm1 : ∀ i, 1 ≤ m i := fun i => ge_of_tendsto' (hmi i) fun n => ((h n).1 i).1
  have hm2 : ∀ i, m i ≤ I.M := fun i => le_of_tendsto' (hmi i) fun n => ((h n).1 i).2
  have hRoS : ∀ i, ∑ j, x i j * I.highestOther m i j ≤ ∑ j, x i j * I.val i j := by
    intro i
    have ht : Tendsto (fun n => (1 - b n) * ∑ j, xs n i j * I.highestOther (ms n) i j) atTop
        (𝓝 ((1 - 0) * ∑ j, x i j * I.highestOther m i j)) :=
      (tendsto_const_nhds.sub hb).mul (hP' i)
    rw [sub_zero, one_mul] at ht
    exact le_of_tendsto_of_tendsto' ht (hV' i) fun n => (h n).2.2.2.2.1 i
  refine ⟨fun i => ⟨hm1 i, hm2 i⟩, fun i j => ⟨ge_of_tendsto' (hxij i j) fun n =>
      ((h n).2.1 i j).1, le_of_tendsto' (hxij i j) fun n => ((h n).2.1 i j).2⟩,
    fun i j hpos => ⟨fun i' => ?_, ?_⟩, fun j => ?_, fun i => ?_, fun i hne => ?_⟩
  · have hev : ∀ᶠ n in atTop, 0 < xs n i j := (hxij i j).eventually (lt_mem_nhds hpos)
    have ht : Tendsto (fun n => (1 - b n) * I.bid (ms n) i' j) atTop
        (𝓝 ((1 - 0) * I.bid m i' j)) := (tendsto_const_nhds.sub hb).mul (hbid i' j)
    rw [sub_zero, one_mul] at ht
    exact le_of_tendsto_of_tendsto ht (hbid i j)
      (hev.mono fun n hn => (h n).2.2.1 i j hn i')
  · rw [heff]; unfold Instance.bid
    exact mul_nonneg (by linarith [hm1 i]) (hV.1 i j)
  · have hs : Tendsto (fun n => ∑ i, xs n i j) atTop (𝓝 (∑ i, x i j)) :=
      tendsto_finset_sum _ fun i _ => hxij i j
    have h1 : ∑ i, x i j = 1 := by
      have hc : Tendsto (fun n => ∑ i, xs n i j) atTop (𝓝 1) := by
        simp only [fun n => (h n).2.2.2.1 j]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hs hc
    refine ⟨h1.le, fun hlt => ?_⟩
    rw [h1] at hlt; exact absurd hlt (lt_irrefl 1)
  · simp only [hprice]; exact hRoS i
  · have hlt : m i < I.M := lt_of_le_of_ne (hm2 i) hne
    have hev : ∀ᶠ n in atTop, ms n i < I.M := (hmi i).eventually (gt_mem_nhds hlt)
    have ht : Tendsto (fun n => (1 + b n) * ∑ j, xs n i j * I.highestOther (ms n) i j) atTop
        (𝓝 ((1 + 0) * ∑ j, x i j * I.highestOther m i j)) :=
      (tendsto_const_nhds.add hb).mul (hP' i)
    rw [add_zero, one_mul] at ht
    have hle : ∑ j, x i j * I.val i j ≤ ∑ j, x i j * I.highestOther m i j :=
      le_of_tendsto_of_tendsto (hV' i) ht
        (hev.mono fun n hn => (h n).2.2.2.2.2 i (ne_of_lt hn))
    simp only [hprice]
    exact le_antisymm hle (hRoS i)

end AEN

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 ≤ β → β ≤ δ → ∀ m x, I.IsApproxEquilibrium β m x →
      ∃ m' x', I.IsEquilibrium m' x' ∧ (∀ i, |m i - m' i| ≤ ε) ∧
        ∀ i j, |x i j - x' i j| ≤ ε := by
  by_contra hcon
  have key : ∀ n : ℕ, ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 / ((n : ℝ) + 1) ∧ ∃ m x,
      I.IsApproxEquilibrium β m x ∧ ¬ ∃ m' x', I.IsEquilibrium m' x' ∧
        (∀ i, |m i - m' i| ≤ ε) ∧ ∀ i j, |x i j - x' i j| ≤ ε := by
    intro n
    by_contra h
    apply hcon
    refine ⟨1 / ((n : ℝ) + 1), by positivity, fun β h0 h1 m x ha => ?_⟩
    by_contra hh
    exact h ⟨β, h0, h1, m, x, ha, hh⟩
  choose b hb0 hb1 ms xs hap hbad using key
  set box : Set ((N → ℝ) × (N → S → ℝ)) := (Set.univ.pi fun _ : N => Set.Icc (1 : ℝ) I.M) ×ˢ
      (Set.univ.pi fun _ : N => Set.univ.pi fun _ : S => Set.Icc (0 : ℝ) 1)
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  have hin : ∀ n, (ms n, xs n) ∈ box := fun n =>
    ⟨fun i _ => (hap n).1 i, fun i _ j _ => (hap n).2.1 i j⟩
  obtain ⟨⟨m, x⟩, _, φ, hφ, hlim⟩ := hbox.tendsto_subseq hin
  have hm : Tendsto (fun n => ms (φ n)) atTop (𝓝 m) := (continuous_fst.tendsto _).comp hlim
  have hx : Tendsto (fun n => xs (φ n)) atTop (𝓝 x) := (continuous_snd.tendsto _).comp hlim
  have hb : Tendsto (fun n => b (φ n)) atTop (𝓝 0) := by
    have hup := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => hb0 (φ n)) (fun n => hb1 (φ n))
  have heq := AEN.limit_eq I hV hNR (fun n => b (φ n)) hb (fun n => ms (φ n)) (fun n => xs (φ n))
    (fun n => hap (φ n)) m x hm hx
  have hmi : ∀ᶠ n in atTop, ∀ i, |ms (φ n) i - m i| < ε := by
    refine Filter.eventually_all.2 fun i => ?_
    have := (tendsto_pi_nhds.1 hm i).eventually (Metric.ball_mem_nhds (m i) hε)
    exact this.mono fun n hn => by rwa [Real.dist_eq] at hn
  have hxi : ∀ᶠ n in atTop, ∀ i j, |xs (φ n) i j - x i j| < ε := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hx i) j).eventually
      (Metric.ball_mem_nhds (x i j) hε)
    exact this.mono fun n hn => by rwa [Real.dist_eq] at hn
  obtain ⟨n, hn1, hn2⟩ := (hmi.and hxi).exists
  exact hbad (φ n) ⟨m, x, heq, fun i => (hn1 i).le, fun i j => (hn2 i j).le⟩
