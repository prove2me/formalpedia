-- Prove2me | solution 1 for CondGeoVerif.program_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:29:09.390168+00:00
-- url     : https://prove2.me/submissions/3f552181-b97d-4a7f-a115-e62dcba63031

import Mathlib
import Definitions.hex_36.hex_36.Def_CondGeoVerif_Mprog


open MeasureTheory

lemma condGeoVerif_pl_ind_meas {r : ℕ} (D : CondGeoVerif.Vec r → Bool) (hD : Measurable D) :
    Measurable (fun z => CondGeoVerif.ind (D z)) :=
  (Measurable.of_discrete (f := CondGeoVerif.ind)).comp hD

lemma condGeoVerif_pl_ind_bounds (b : Bool) : 0 ≤ CondGeoVerif.ind b ∧ CondGeoVerif.ind b ≤ 1 := by
  cases b <;> simp [CondGeoVerif.ind]

lemma condGeoVerif_pl_int {r : ℕ} (e : CondGeoVerif.Vec r → ℝ) (he : Measurable e)
    (hb : ∀ z, 0 ≤ e z ∧ e z ≤ 1) (D : CondGeoVerif.Vec r → Bool) (hD : Measurable D) :
    Integrable (fun z => e z * CondGeoVerif.ind (D z)) (CondGeoVerif.gauss r) := by
  refine Integrable.of_bound (C := 1)
    (he.mul (condGeoVerif_pl_ind_meas D hD)).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro z
  obtain ⟨h0, h1⟩ := hb z
  obtain ⟨i0, i1⟩ := condGeoVerif_pl_ind_bounds (D z)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 i0)]
  nlinarith

lemma condGeoVerif_pl_le_one {r : ℕ} (e : CondGeoVerif.Vec r → ℝ) (he : Measurable e)
    (hb : ∀ z, 0 ≤ e z ∧ e z ≤ 1) (D : CondGeoVerif.Vec r → Bool) (hD : Measurable D) :
    ∫ z, e z * CondGeoVerif.ind (D z) ∂(CondGeoVerif.gauss r) ≤ 1 := by
  have h := integral_mono (condGeoVerif_pl_int e he hb D hD)
    (integrable_const (1 : ℝ) (μ := CondGeoVerif.gauss r)) (fun z => by
      obtain ⟨h0, h1⟩ := hb z
      obtain ⟨i0, i1⟩ := condGeoVerif_pl_ind_bounds (D z)
      show e z * CondGeoVerif.ind (D z) ≤ 1
      nlinarith)
  simpa using h

lemma condGeoVerif_pl_key {r : ℕ} (e : CondGeoVerif.Vec r → ℝ) (he : Measurable e)
    (hb : ∀ z, 0 ≤ e z ∧ e z ≤ 1) (D D' : CondGeoVerif.Vec r → Bool)
    (hD : Measurable D) (hD' : Measurable D') :
    ∫ z, e z * CondGeoVerif.ind (D z) ∂(CondGeoVerif.gauss r) ≤
      ∫ z, e z * CondGeoVerif.ind (D' z) ∂(CondGeoVerif.gauss r) +
        (CondGeoVerif.gauss r {z | D z ≠ D' z}).toReal := by
  have hS : MeasurableSet {z | D z ≠ D' z} := (measurableSet_eq_fun hD hD').compl
  have hI : Integrable (Set.indicator {z | D z ≠ D' z} (fun _ => (1 : ℝ)))
      (CondGeoVerif.gauss r) := (integrable_const (1 : ℝ)).indicator hS
  have hval : ∫ z, Set.indicator {z | D z ≠ D' z} (fun _ => (1 : ℝ)) z ∂(CondGeoVerif.gauss r)
      = (CondGeoVerif.gauss r {z | D z ≠ D' z}).toReal := by
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [← hval, ← integral_add (condGeoVerif_pl_int e he hb D' hD') hI]
  refine integral_mono (condGeoVerif_pl_int e he hb D hD)
    ((condGeoVerif_pl_int e he hb D' hD').add hI) (fun z => ?_)
  obtain ⟨h0, h1⟩ := hb z
  show e z * CondGeoVerif.ind (D z) ≤
    e z * CondGeoVerif.ind (D' z) + Set.indicator {z | D z ≠ D' z} (fun _ => (1 : ℝ)) z
  by_cases hz : D z = D' z
  · have : z ∉ {z | D z ≠ D' z} := by simpa using hz
    rw [Set.indicator_of_notMem this, hz, add_zero]
  · have : z ∈ {z | D z ≠ D' z} := hz
    rw [Set.indicator_of_mem this]
    obtain ⟨i0, i1⟩ := condGeoVerif_pl_ind_bounds (D z)
    obtain ⟨j0, j1⟩ := condGeoVerif_pl_ind_bounds (D' z)
    nlinarith

lemma condGeoVerif_pl_one_side {r : ℕ} {η : ℝ} (j : Fin 2)
    (D D' : CondGeoVerif.Vec r → Bool) (hD : Measurable D) (hD' : Measurable D')
    (hne : (CondGeoVerif.errorAllocs j η r).Nonempty) :
    CondGeoVerif.Mprog j η D ≤ CondGeoVerif.Mprog j η D' +
      (CondGeoVerif.gauss r {z | D z ≠ D' z}).toReal := by
  have hbdd : BddAbove ((fun e => ∫ z, e z * CondGeoVerif.ind (D' z) ∂(CondGeoVerif.gauss r)) ''
      CondGeoVerif.errorAllocs j η r) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact condGeoVerif_pl_le_one e he.1 he.2.1 D' hD'
  unfold CondGeoVerif.Mprog
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨e, he, rfl⟩
  exact (condGeoVerif_pl_key e he.1 he.2.1 D D' hD hD').trans
    (add_le_add_left (le_csSup hbdd ⟨e, he, rfl⟩) _)

theorem solution {r : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (j : Fin 2)
    (D D' : CondGeoVerif.Vec r → Bool) (hD : Measurable D) (hD' : Measurable D') :
    |CondGeoVerif.Mprog j η D - CondGeoVerif.Mprog j η D'| ≤
      (CondGeoVerif.gauss r {z | D z ≠ D' z}).toReal := by
  rcases (CondGeoVerif.errorAllocs j η r).eq_empty_or_nonempty with h | h
  · simp [CondGeoVerif.Mprog, h]
  · have h1 := condGeoVerif_pl_one_side j D D' hD hD' h
    have h2 := condGeoVerif_pl_one_side j D' D hD' hD h
    have hs : {z | D' z ≠ D z} = {z | D z ≠ D' z} := by
      ext z; exact ne_comm
    rw [hs] at h2
    rw [abs_sub_le_iff]
    constructor <;> linarith
