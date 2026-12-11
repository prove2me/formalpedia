-- Prove2me | solution 1 for PopRAM.fact_4_meeting
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-11T17:34:23.642402+00:00
-- url     : https://prove2.me/submissions/35ec53c1-bae4-4251-9224-722c3a81a27c

import Mathlib
import Definitions.hex_9f.hex_26.Def_PopRAM_Meeting

set_option autoImplicit false
open MeasureTheory PopRAM Filter
open scoped ENNReal Topology

private theorem pairCard (n : ℕ) : Fintype.card (Pair n) = n * (n - 1) := by
  classical
  let s := (Finset.univ : Finset (Fin n)).offDiag
  let e : Pair n ≃ ↥s := Equiv.subtypeEquivRight fun p => by simp [s, Finset.mem_offDiag]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.offDiag_card]
  simp [Nat.mul_sub]

private theorem oneStep (n : ℕ) (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    (pairPMF n hn).toMeasure {p | meets a b p = true} = 2 / ((n * (n-1) : ℕ) : ℝ≥0∞) := by
  classical
  let l : Pair n := ⟨(a,b), hab⟩
  let r : Pair n := ⟨(b,a), hab.symm⟩
  let : Nonempty (Pair n) := ⟨l⟩
  have ne : l ≠ r := fun e => hab (congrArg (fun p : Pair n => p.val.1) e)
  have he : {p | meets a b p = true} = (({l,r} : Finset (Pair n)) : Set (Pair n)) := by
    ext p; change (meets a b p = true) ↔ p ∈ ({l,r} : Finset (Pair n))
    simp only [Finset.mem_insert, Finset.mem_singleton, meets, decide_eq_true_eq]
    constructor
    · exact Or.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
    · exact Or.imp (congrArg Subtype.val) (congrArg Subtype.val)
  rw [he]; unfold pairPMF
  rw [PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete]
  simp [ne, pairCard]

private theorem tailIff {n : ℕ} (a b : Fin n) (k : ℕ) (ω : ℕ → Pair n) :
    (k : ℕ∞) < meetTime a b ω ↔ ∀ t < k, meets a b (ω t) ≠ true := by
  rw [← ENat.natCast_add_one_le_iff, meetTime]
  simp only [le_iInf_iff]
  constructor
  · intro h t htk ht
    have hl := h t ht
    have ht' : k+1 ≤ t+1 := by exact_mod_cast hl
    omega
  · intro h t ht
    have hkt : k ≤ t := by by_contra! lt; exact h t lt ht
    exact_mod_cast Nat.succ_le_succ hkt

private theorem countTails (x : ℕ∞) : (x : ℝ≥0∞) = ∑' k : ℕ, (if (k : ℕ∞) < x then 1 else 0) := by
  classical
  induction x using WithTop.recTopCoe with
  | top =>
    change ENat.toENNReal ⊤ = ∑' k : ℕ, (if (k : ℕ∞) < ⊤ then 1 else 0)
    simp
  | coe m =>
    change ENat.toENNReal (m : ℕ∞) = ∑' k : ℕ, (if (k : ℕ∞) < (m : ℕ∞) then 1 else 0)
    simp only [ENat.toENNReal_coe, Nat.cast_lt]
    rw [tsum_eq_sum (s := Finset.range m)]
    · symm
      calc
        _ = ∑ _k ∈ Finset.range m, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.mp hk)
        _ = _ := by simp
    · intro k hk; simp_all

theorem solution (n : ℕ) (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    sched n {ω | meetTime a b ω = ⊤} = 0 ∧
    ∫⁻ ω, (meetTime a b ω : ℝ≥0∞) ∂(sched n) = ((n * (n - 1) : ℕ) : ℝ≥0∞) / 2 := by
  classical
  let μ := (pairPMF n hn).toMeasure
  let H := {p | meets a b p = true}
  let T := fun k : ℕ => {ω | (k : ℕ∞) < meetTime a b ω}
  have eqT (k : ℕ) : T k = Set.pi (↑(Finset.range k)) (fun _ => Hᶜ) := by
    ext ω; simp [T, H, tailIff, Set.mem_pi]
  have hm (k : ℕ) : MeasurableSet (T k) := by
    rw [eqT]; exact (measurableSet_pi (Finset.countable_toSet _)).2 (.inl fun _ _ => MeasurableSet.of_discrete)
  have htail (k : ℕ) : sched n (T k) = (μ Hᶜ)^k := by
    rw [eqT, sched, dif_pos hn, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    simp [μ]
  have hp : μ H = 2 / ((n*(n-1) : ℕ) : ℝ≥0∞) := oneStep n hn a b hab
  have hsub : μ Hᶜ = 1 - μ H := prob_compl_eq_one_sub MeasurableSet.of_discrete
  have hpos : μ H ≠ 0 := by rw [hp]; exact ENNReal.div_ne_zero.mpr ⟨by norm_num, ENNReal.natCast_ne_top _⟩
  have hlt : μ Hᶜ < 1 := hsub ▸ ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos
  constructor
  · apply le_antisymm _ bot_le
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
    intro k; rw [← htail]
    exact measure_mono fun ω h => by change (k : ℕ∞) < meetTime a b ω; rw [show meetTime a b ω = ⊤ from h]; simp
  · calc
      _ = ∫⁻ ω, ∑' k, (T k).indicator (1 : (ℕ → Pair n) → ℝ≥0∞) ω ∂sched n := by
        apply lintegral_congr; intro ω; simpa [T, Set.indicator] using countTails (meetTime a b ω)
      _ = ∑' k, sched n (T k) := by
        rw [lintegral_tsum (f := fun k => (T k).indicator (1 : (ℕ → Pair n) → ℝ≥0∞)) (fun k => (measurable_const.indicator (hm k)).aemeasurable)]
        simp only [lintegral_indicator_one (hm _)]
      _ = ((n*(n-1) : ℕ) : ℝ≥0∞) / 2 := by
        simp_rw [htail]; rw [ENNReal.tsum_geometric, hsub, ENNReal.sub_sub_cancel ENNReal.one_ne_top (prob_le_one), hp,
          ENNReal.inv_div (Or.inr (by norm_num)) (Or.inr (by norm_num))]
