-- Prove2me | solution 1 for RRV16.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-08T19:22:44.758413+00:00
-- url     : https://prove2.me/submissions/4b291825-fc59-43c2-9447-672130732aa5

import Definitions.hex_43.hex_83.Def_RRV16_Interaction

open RRV16

private theorem rrv_schedule_snoc {Y : Type} (G : PureGame Y) (h : List Y) (y : Y) :
    schedule G (h ++ [y]) = schedule G h ++ [G.eps h] := by
  unfold schedule
  rw [List.length_append]
  simp only [List.length_singleton, List.range_succ, List.map_append, List.map_singleton,
    List.take_append_of_le_length (le_refl h.length), List.take_length]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.take_append_of_le_length (Nat.le_of_lt (List.mem_range.mp hi))]

private theorem rrv_run_allowed {Y : Type} (G : PureGame Y) (allow : List ℝ → Prop)
    (b : Bool) (k : ℕ) (h t : List Y) (ht : t ∈ (run G allow b k h).support) :
    t = h ∨ allow (schedule G t) := by
  classical
  induction k generalizing h with
  | zero => exact Or.inl ((PMF.mem_support_pure_iff _ _).mp ht)
  | succ k ih =>
    rw [run] at ht
    split at ht
    · rename_i permit
      obtain ⟨y, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
      rcases ih (h ++ [y]) hy with heq | ok
      · subst t
        exact Or.inr (by rwa [rrv_schedule_snoc])
      · exact Or.inr ok
    · exact Or.inl ((PMF.mem_support_pure_iff _ _).mp ht)

private theorem rrv_stopped_allowed {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (allow : List ℝ → Prop) (b : Bool) (k : ℕ) {v : S × List Y}
    (hv : v ∈ (view seed G allow b k).support) :
    v.2 = [] ∨ allow (schedule (G v.1) v.2) := by
  unfold view at hv
  obtain ⟨s, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
  obtain ⟨h, hh, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  exact rrv_run_allowed (G s) allow b k [] h hh

private theorem rrv_run_dom {Y : Type} (G : PureGame Y) (allow : List ℝ → Prop)
    (b : Bool) (k : ℕ) (h t : List Y) :
    run G allow b k h t ≤
      ENNReal.ofReal (Real.exp ((schedule G t).sum - (schedule G h).sum)) *
        run G allow (!b) k h t := by
  classical
  have hbase (h : List Y) : PMF.pure h t ≤
      ENNReal.ofReal (Real.exp ((schedule G t).sum - (schedule G h).sum)) * PMF.pure h t := by
    by_cases ht : t = h <;> simp [ht]
  induction k generalizing h with
  | zero => exact hbase h
  | succ k ih =>
    simp only [run]
    split
    · simp only [PMF.bind_apply]
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro y
      have hiy := ih (h ++ [y])
      rw [rrv_schedule_snoc, List.sum_append, List.sum_singleton] at hiy
      calc
        _ ≤ _ := mul_le_mul' (G.pure_dp b h y) hiy
        _ = _ := by
          rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          congr 3
          ring
    · exact hbase h

private theorem rrv_view_mass {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (allow : List ℝ → Prop) (b : Bool) (k : ℕ) (s : S) (t : List Y) :
    view seed G allow b k (s,t) = seed s * run (G s) allow b k [] t := by
  classical
  simp only [view, PMF.bind_apply]
  rw [tsum_eq_single s]
  · simp [PMF.map_apply]
  · intro a ha
    simp [PMF.map_apply, Ne.symm ha]

private theorem rrv_view_dom {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (allow : List ℝ → Prop) (b : Bool) (k : ℕ) (v : S × List Y) :
    view seed G allow b k v ≤ ENNReal.ofReal (Real.exp (schedule (G v.1) v.2).sum) *
      view seed G allow (!b) k v := by
  rcases v with ⟨s,t⟩
  rw [rrv_view_mass, rrv_view_mass]
  have h := rrv_run_dom (G s) allow b k [] t
  simp only [schedule, List.length_nil, List.range_zero, List.map_nil, List.sum_nil, sub_zero] at h
  calc
    _ ≤ _ := mul_le_mul_right (a := seed s) h
    _ = _ := by ac_rfl

private theorem stopped_pure_path_bound {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (allow : List ℝ → Prop) (b : Bool) (k : ℕ) {v : S × List Y}
    (hv : v ∈ (view seed G allow b k).support) :
    (view seed G allow (!b) k) v ≠ 0 ∧
      |Real.log (((view seed G allow b k) v).toReal / ((view seed G allow (!b) k) v).toReal)| ≤
      (schedule (G v.1) v.2).sum := by
  let p := view seed G allow b k
  let q := view seed G allow (!b) k
  let c := (schedule (G v.1) v.2).sum
  have h₁ : p v ≤ ENNReal.ofReal (Real.exp c) * q v := rrv_view_dom seed G allow b k v
  have h₂ : q v ≤ ENNReal.ofReal (Real.exp c) * p v := by
    simpa [p, q, c] using rrv_view_dom seed G allow (!b) k v
  have hp : p v ≠ 0 := (PMF.mem_support_iff _ _).mp hv
  have hq : q v ≠ 0 := fun h => hp (by simpa [h] using h₁)
  refine ⟨hq, ?_⟩
  have hp' := ENNReal.toReal_pos hp (p.apply_ne_top v)
  have hq' := ENNReal.toReal_pos hq (q.apply_ne_top v)
  have log_le {a d : PMF (S × List Y)} (hm : a v ≤ ENNReal.ofReal (Real.exp c) * d v)
      (ha : 0 < (a v).toReal) (hd : 0 < (d v).toReal) :
      Real.log ((a v).toReal / (d v).toReal) ≤ c := by
    apply (Real.log_le_iff_le_exp (div_pos ha hd)).mpr
    apply (div_le_iff₀ hd).mpr
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (d.apply_ne_top v)) hm
  change |Real.log ((p v).toReal / (q v).toReal)| ≤ c
  apply abs_le.mpr
  constructor
  · have h := log_le h₂ hq' hp'
    rw [Real.log_div hq'.ne' hp'.ne'] at h
    rw [Real.log_div hp'.ne' hq'.ne']
    linarith
  · exact log_le h₁ hp' hq'

private theorem rrv_no_excess {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (allow : List ℝ → Prop) (b : Bool) (k : ℕ) (cap : S × List Y → ℝ)
    (hcap : ∀ v ∈ (view seed G allow b k).support, (schedule (G v.1) v.2).sum ≤ cap v) :
    let p := view seed G allow b k
    let q := view seed G allow (!b) k
    p.toOuterMeasure {v | (cap v : WithTop ℝ) < absLoss p q v} = 0 := by
  classical
  let p := view seed G allow b k
  let q := view seed G allow (!b) k
  apply (p.toOuterMeasure_apply_eq_zero_iff _).2
  apply Set.disjoint_left.mpr
  intro v hv hbad
  have hp : p v ≠ 0 := (p.mem_support_iff v).mp hv
  obtain ⟨hq, hpath⟩ := stopped_pure_path_bound seed G allow b k hv
  change q v ≠ 0 at hq
  change (cap v : WithTop ℝ) < absLoss p q v at hbad
  have hlarge : cap v < |Real.log ((p v).toReal / (q v).toReal)| := by
    simpa [absLoss, hp, hq] using hbad
  exact (not_lt_of_ge (hpath.trans (hcap v hv))) hlarge

theorem solution (k : ℕ) (E δ : ℝ) (hE : 0 ≤ E) (_hδ : 0 ≤ δ) :
    IsOdometer k δ (fun es => ↑es.sum) ∧ IsFilter k E δ (fun es => es.sum ≤ E) := by
  constructor
  · intro S Y seed G
    have hz := rrv_no_excess seed G (fun _ => True) false k
      (fun v => (schedule (G v.1) v.2).sum) (fun _ _ => le_rfl)
    exact hz.le.trans bot_le
  · intro S Y seed G b
    let allow (es : List ℝ) := es.sum ≤ E
    have safe : ∀ v ∈ (view seed G allow b k).support, (schedule (G v.1) v.2).sum ≤ E := by
      intro v hv
      rcases rrv_stopped_allowed seed G allow b k hv with hnil | accepted
      · simpa [hnil, schedule] using hE
      · exact accepted
    exact (rrv_no_excess seed G allow b k (fun _ => E) safe).le.trans bot_le
