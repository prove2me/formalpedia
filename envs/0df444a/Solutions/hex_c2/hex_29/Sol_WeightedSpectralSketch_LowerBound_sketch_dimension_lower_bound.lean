-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.sketch_dimension_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:49:33.964155+00:00
-- url     : https://prove2.me/submissions/2ac6ff6e-85f2-43fc-be2a-246b675f9649

import Mathlib
import Definitions.hex_fd.hex_be.Def_WeightedSpectralSketch_LowerBound_Graph
import Definitions.hex_cf.hex_84.Def_WeightedSpectralSketch_LowerBound_Anchor
import Theorems.hex_72.hex_31.Thm_WeightedSpectralSketch_LowerBound_anchored_reduction
import Theorems.hex_41.hex_68.Thm_WeightedSpectralSketch_LowerBound_core_bound

universe u

open MeasureTheory Matrix
open scoped ENNReal


namespace WeightedSpectralSketch.LowerBound.MainAux

variable {n n' : ℕ} (h : n' ≤ n)

/-- vertex embedding -/
def ι : Fin n' → Fin n := Fin.castLE h

lemma ι_inj : Function.Injective (ι h) := Fin.castLE_injective h

/-- edge embedding -/
def eι (e : EdgeSlot (Fin n')) : EdgeSlot (Fin n) :=
  ⟨e.1.map (ι h), by rw [Sym2.isDiag_map (ι_inj h)]; exact e.2⟩

lemma eι_inj : Function.Injective (eι h) := by
  intro a b hab
  apply Subtype.ext
  exact Sym2.map.injective (ι_inj h) (congrArg Subtype.val hab)

/-- padding of weights by zero -/
noncomputable def pad (w : EdgeSlot (Fin n') → ℝ) (e : EdgeSlot (Fin n)) : ℝ :=
  ∑ e', if eι h e' = e then w e' else 0

/-- extension of a vector by zero -/
noncomputable def ext (x : Fin n' → ℝ) (v : Fin n) : ℝ :=
  ∑ u, if ι h u = v then x u else 0

lemma pad_eι (w : EdgeSlot (Fin n') → ℝ) (e' : EdgeSlot (Fin n')) : pad h w (eι h e') = w e' := by
  unfold pad
  rw [Finset.sum_eq_single e']
  · simp
  · intro b _ hb; rw [if_neg]; exact fun hh => hb (eι_inj h hh)
  · simp

lemma pad_zero (w : EdgeSlot (Fin n') → ℝ) (e : EdgeSlot (Fin n)) (he : ∀ e', eι h e' ≠ e) :
    pad h w e = 0 := by
  unfold pad
  exact Finset.sum_eq_zero fun e' _ => if_neg (he e')

lemma ext_ι (x : Fin n' → ℝ) (u : Fin n') : ext h x (ι h u) = x u := by
  unfold ext
  rw [Finset.sum_eq_single u]
  · simp
  · intro b _ hb; rw [if_neg]; exact fun hh => hb (ι_inj h hh)
  · simp

lemma ext_zero (x : Fin n' → ℝ) (v : Fin n) (hv : ∀ u, ι h u ≠ v) : ext h x v = 0 := by
  unfold ext
  exact Finset.sum_eq_zero fun u _ => if_neg (hv u)

lemma mulVec_pad {N : ℕ} (A : Fin N → EdgeSlot (Fin n) → ℝ) (w : EdgeSlot (Fin n') → ℝ) :
    Matrix.of A *ᵥ pad h w = Matrix.of (fun r e' => A r (eι h e')) *ᵥ w := by
  funext r
  simp only [mulVec, dotProduct, of_apply, pad, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [Finset.sum_eq_single (eι h e')]
  · simp
  · intro b _ hb; rw [if_neg]; · simp
    exact fun hh => hb hh.symm
  · simp

/-- sums over `Fin n` of functions vanishing off the range of `ι` -/
lemma sum_range {β : Type*} [AddCommMonoid β] (F : Fin n → β) (hF : ∀ v, (∀ u, ι h u ≠ v) → F v = 0) :
    ∑ v, F v = ∑ u, F (ι h u) := by
  have : (Finset.univ.map ⟨ι h, ι_inj h⟩) ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  rw [← Finset.sum_subset this]
  · rw [Finset.sum_map]; rfl
  · intro v _ hv
    apply hF v
    intro u hu
    apply hv
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨u, hu⟩

lemma pairWeight_pad_ι (w : EdgeSlot (Fin n') → ℝ) (u u' : Fin n') :
    pairWeight (pad h w) (ι h u) (ι h u') = pairWeight w u u' := by
  unfold pairWeight
  by_cases huu : u = u'
  · subst huu; simp
  · have h2 : ι h u ≠ ι h u' := fun hh => huu (ι_inj h hh)
    rw [dif_neg h2, dif_neg huu]
    have : (⟨s(ι h u, ι h u'), by simpa using h2⟩ : EdgeSlot (Fin n)) =
        eι h ⟨s(u, u'), by simpa using huu⟩ := by
      apply Subtype.ext; simp [eι]
    rw [this, pad_eι]

lemma pairWeight_pad_off (w : EdgeSlot (Fin n') → ℝ) (v v' : Fin n)
    (hv : (∀ u, ι h u ≠ v) ∨ (∀ u, ι h u ≠ v')) : pairWeight (pad h w) v v' = 0 := by
  unfold pairWeight
  by_cases hvv : v = v'
  · simp [hvv]
  · rw [dif_neg hvv]
    apply pad_zero
    intro e' he'
    have hmem : v ∈ (eι h e').1 ∧ v' ∈ (eι h e').1 := by rw [he']; simp
    rcases hv with hv | hv
    · obtain ⟨a, _, ha⟩ := Sym2.mem_map.1 hmem.1
      exact hv a ha
    · obtain ⟨a, _, ha⟩ := Sym2.mem_map.1 hmem.2
      exact hv a ha

lemma laplacianForm_pad (w : EdgeSlot (Fin n') → ℝ) (x : Fin n' → ℝ) :
    laplacianForm (pad h w) (ext h x) = laplacianForm w x := by
  unfold laplacianForm SpectralSparsify.Sampling.lapForm
  congr 1
  rw [sum_range h]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [sum_range h]
    · refine Finset.sum_congr rfl fun u' _ => ?_
      rw [pairWeight_pad_ι, ext_ι, ext_ι]
    · intro v' hv'
      rw [pairWeight_pad_off h w _ _ (Or.inr hv'), zero_mul]
  · intro v hv
    exact Finset.sum_eq_zero fun v' _ => by rw [pairWeight_pad_off h w _ _ (Or.inl hv), zero_mul]

lemma quad_ext (L : Matrix (Fin n) (Fin n) ℝ) (x : Fin n' → ℝ) :
    ext h x ⬝ᵥ (L *ᵥ ext h x) = x ⬝ᵥ (Matrix.of (fun u u' => L (ι h u) (ι h u')) *ᵥ x) := by
  simp only [dotProduct, mulVec, of_apply]
  rw [sum_range h]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [ext_ι]
    congr 1
    rw [sum_range h]
    · refine Finset.sum_congr rfl fun u' _ => ?_
      rw [ext_ι]
    · intro v' hv'; rw [ext_zero h x v' hv', mul_zero]
  · intro v hv; rw [ext_zero h x v hv, zero_mul]

lemma approx_restrict (ε : ℝ) (w : EdgeSlot (Fin n') → ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : IsSpectralApprox ε (pad h w) L) :
    IsSpectralApprox ε w (Matrix.of (fun u u' => L (ι h u) (ι h u'))) := by
  refine ⟨?_, fun x => ?_⟩
  · have hs := hL.1
    ext u u'
    simp only [transpose_apply, of_apply]
    have := congrFun (congrFun hs (ι h u')) (ι h u)
    simp only [transpose_apply] at this
    exact this.symm
  · have := hL.2 (ext h x)
    rw [laplacianForm_pad, quad_ext] at this
    exact this

/-- the restricted sketch -/
noncomputable def restrictSketch {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (S : LinearSketch (Fin n) N Ω) :
    LinearSketch (Fin n') N Ω where
  A := fun ω r e' => S.A ω r (eι h e')
  D := fun ω m u u' => S.D ω m (ι h u) (ι h u')
  measurable_A := by
    have hA := S.measurable_A
    refine measurable_pi_lambda _ fun r => measurable_pi_lambda _ fun e' => ?_
    exact (measurable_pi_apply (eι h e')).comp ((measurable_pi_apply r).comp hA)
  measurable_D := by
    have hD := S.measurable_D
    refine measurable_pi_lambda _ fun u => measurable_pi_lambda _ fun u' => ?_
    exact (measurable_pi_apply (ι h u')).comp ((measurable_pi_apply (ι h u)).comp hD)

lemma successProb_restrict {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : LinearSketch (Fin n) N Ω) (ε : ℝ) (w : EdgeSlot (Fin n') → ℝ) :
    successProb P S ε (pad h w) ≤ successProb P (restrictSketch h S) ε w := by
  unfold successProb
  apply measure_mono
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hm : Matrix.of ((restrictSketch h S).A ω) *ᵥ w = Matrix.of (S.A ω) *ᵥ pad h w := by
    rw [mulVec_pad]; rfl
  rw [hm]
  exact approx_restrict h ε w _ hω

end WeightedSpectralSketch.LowerBound.MainAux



namespace WeightedSpectralSketch.LowerBound.MainAux

lemma cycDist_bounds {ℓ : ℕ} (i j : Fin ℓ) (hij : i ≠ j) :
    1 ≤ cycDist ℓ i j ∧ 2 * cycDist ℓ i j ≤ ℓ := by
  unfold cycDist Nat.dist
  have := i.2; have := j.2
  have : (i : ℕ) ≠ j := fun hh => hij (Fin.ext hh)
  omega

lemma slotWeight_bounds {ℓ b : ℕ} (hℓ : 2 ≤ ℓ) (hb : 1 ≤ b) (p p' : Fin ℓ × Fin b) :
    1 / ((2 * (ℓ * b) : ℕ) : ℝ) ^ 3 ≤ slotWeight ℓ b (((2 * (ℓ * b) : ℕ) : ℝ) ^ 2) p p' ∧
      slotWeight ℓ b (((2 * (ℓ * b) : ℕ) : ℝ) ^ 2) p p' ≤ ((2 * (ℓ * b) : ℕ) : ℝ) ^ 2 := by
  have hℓr : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn : ((2 * (ℓ * b) : ℕ) : ℝ) = 2 * (ℓ * b) := by push_cast; ring
  rw [hn]
  have hn1 : (1 : ℝ) ≤ 2 * (ℓ * b) := by nlinarith
  unfold slotWeight
  split_ifs with hp
  · constructor
    · rw [div_le_iff₀ (by positivity)]
      calc (1 : ℝ) ≤ (2 * (ℓ * b)) ^ 5 := one_le_pow₀ hn1
        _ = (2 * (ℓ * b)) ^ 2 * (2 * (ℓ * b)) ^ 3 := by ring
    · exact le_rfl
  · obtain ⟨h1, h2⟩ := cycDist_bounds p.1 p'.1 hp
    have hL1 : (1 : ℝ) ≤ cycDist ℓ p.1 p'.1 := by exact_mod_cast h1
    have hL2 : 2 * (cycDist ℓ p.1 p'.1 : ℝ) ≤ ℓ := by exact_mod_cast h2
    set L : ℝ := (cycDist ℓ p.1 p'.1 : ℝ)
    have hLpos : 0 < L := by linarith
    constructor
    · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      -- L^4 ≤ (ℓ/2)^4, so ℓ/(16 b²) ≥ ... ; show L^4 ≤ ℓ/(16 b²) * (2ℓb)^3
      have hL4 : L ^ 4 ≤ (ℓ / 2) ^ 4 := by
        apply pow_le_pow_left₀ hLpos.le; linarith
      have : (ℓ / 2 : ℝ) ^ 4 ≤ ℓ / (16 * b ^ 2) * (2 * (ℓ * b)) ^ 3 := by
        rw [show (ℓ / (16 * (b : ℝ) ^ 2)) * (2 * (ℓ * b)) ^ 3 = ℓ ^ 4 * b / 2 by field_simp; ring]
        have : (ℓ / 2 : ℝ) ^ 4 = ℓ ^ 4 / 16 := by ring
        rw [this]
        have : (0 : ℝ) ≤ ℓ ^ 4 := by positivity
        nlinarith
      linarith
    · rw [div_le_iff₀ (by positivity)]
      have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
      have h16 : (ℓ : ℝ) / (16 * b ^ 2) ≤ ℓ := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ b ^ 2 := one_le_pow₀ hbr
        nlinarith
      have : (ℓ : ℝ) ≤ (2 * (ℓ * b)) ^ 2 := by nlinarith
      have h0 : (0 : ℝ) ≤ (2 * (ℓ * b)) ^ 2 := by positivity
      nlinarith

lemma anchSlotWeight_bounds {ℓ b : ℕ} (hℓ : 2 ≤ ℓ) (hb : 1 ≤ b) (p p' : AnchSlot ℓ b) :
    anchSlotWeight ℓ b (((2 * (ℓ * b) : ℕ) : ℝ) ^ 2) p p' = 0 ∨
      (1 / ((2 * (ℓ * b) : ℕ) : ℝ) ^ 3 ≤ anchSlotWeight ℓ b (((2 * (ℓ * b) : ℕ) : ℝ) ^ 2) p p' ∧
      anchSlotWeight ℓ b (((2 * (ℓ * b) : ℕ) : ℝ) ^ 2) p p' ≤ ((2 * (ℓ * b) : ℕ) : ℝ) ^ 2) := by
  have hbnd := slotWeight_bounds hℓ hb (ℓ := ℓ) (b := b)
  have hn1 : (1 : ℝ) ≤ ((2 * (ℓ * b) : ℕ) : ℝ) := by
    have : 1 ≤ 2 * (ℓ * b) := by nlinarith
    exact_mod_cast this
  rcases p with p | p <;> rcases p' with p' | p'
  · right
    simp only [anchSlotWeight]
    refine ⟨?_, le_rfl⟩
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ ((2 * (ℓ * b) : ℕ) : ℝ) ^ 5 := one_le_pow₀ hn1
      _ = _ := by ring
  · left; simp [anchSlotWeight]
  · left; simp [anchSlotWeight]
  · right; simp only [anchSlotWeight]; exact hbnd p p'

lemma anchBaseWeight_bounds {ℓ b : ℕ} (hℓ : 2 ≤ ℓ) (hb : 1 ≤ b) {V : Type*}
    (π : AnchSlot ℓ b ≃ V) (e : EdgeSlot V) :
    anchBaseWeight ℓ b π e = 0 ∨
      (1 / ((2 * (ℓ * b) : ℕ) : ℝ) ^ 3 ≤ anchBaseWeight ℓ b π e ∧
      anchBaseWeight ℓ b π e ≤ ((2 * (ℓ * b) : ℕ) : ℝ) ^ 2) := by
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ u v =>
    have : anchBaseWeight ℓ b π ⟨s(u, v), hz⟩ =
        anchSlotWeight ℓ b (((2 * ℓ * b : ℕ) : ℝ) ^ 2) (π.symm u) (π.symm v) := by
      simp [anchBaseWeight]
    rw [this]
    have h2 : ((2 * ℓ * b : ℕ) : ℝ) = ((2 * (ℓ * b) : ℕ) : ℝ) := by
      congr 1; ring
    rw [h2]
    exact anchSlotWeight_bounds hℓ hb _ _

lemma anchInput_bounds {ℓ b : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ) (hb : 1 ≤ b) {V : Type*}
    (jx jy : Fin b) (π : AnchSlot ℓ b ≃ V) (yes : Bool) (z : EdgeSlot V → ℝ)
    (hz : ∀ e, z e ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) (e : EdgeSlot V) :
    anchInput ℓ b jx jy π yes z e = 0 ∨
      (1 / (2 * ((2 * (ℓ * b) : ℕ) : ℝ) ^ 3) ≤ anchInput ℓ b jx jy π yes z e ∧
      anchInput ℓ b jx jy π yes z e ≤ 2 * ((2 * (ℓ * b) : ℕ) : ℝ) ^ 2) := by
  set m : ℝ := ((2 * (ℓ * b) : ℕ) : ℝ)
  have hm2 : (2 : ℝ) ≤ m := by
    have : 2 ≤ 2 * (ℓ * b) := by nlinarith
    simp only [m]; exact_mod_cast this
  have hz1 := (hz e).1
  have hz2 := (hz e).2
  have hm3 : 0 < m ^ 3 := by positivity
  have hsmall : 1 / (2 * m ^ 3) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [one_le_pow₀ (show (1:ℝ) ≤ m by linarith) (n := 3)]
  have hbig : (1 : ℝ) ≤ 2 * m ^ 2 := by nlinarith
  unfold anchInput
  rcases anchBaseWeight_bounds hℓ hb π e with h0 | ⟨hlo, hhi⟩
  · rw [h0, zero_mul, zero_add]
    split_ifs
    · right; exact ⟨hsmall, hbig⟩
    · left; rfl
  · right
    have hw0 : 0 < anchBaseWeight ℓ b π e := lt_of_lt_of_le (by positivity) hlo
    have h3 : 1 / (2 * m ^ 3) = (1 / m ^ 3) / 2 := by field_simp
    split_ifs
    · constructor
      · rw [h3]; nlinarith
      · nlinarith
    · constructor
      · rw [h3]; nlinarith
      · nlinarith

lemma pad_anchInput_admissible {n n' ℓ b : ℕ} (h : n' ≤ n) (hn' : n' = 2 * (ℓ * b)) [NeZero ℓ]
    (hℓ : 2 ≤ ℓ) (hb : 1 ≤ b) (jx jy : Fin b) (π : AnchSlot ℓ b ≃ Fin n') (yes : Bool)
    (z : EdgeSlot (Fin n') → ℝ) (hz : ∀ e, z e ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) :
    RatioAdmissible (4 * (n : ℝ) ^ 5) (pad h (anchInput ℓ b jx jy π yes z)) := by
  set m : ℝ := ((2 * (ℓ * b) : ℕ) : ℝ)
  have hm2 : (2 : ℝ) ≤ m := by
    have : 2 ≤ 2 * (ℓ * b) := by nlinarith
    simp only [m]; exact_mod_cast this
  have hmn : m ≤ n := by simp only [m]; rw [← hn']; exact_mod_cast h
  refine ⟨1 / (2 * m ^ 3), by positivity, fun e => ?_⟩
  by_cases he : ∃ e', eι h e' = e
  · obtain ⟨e', rfl⟩ := he
    rw [pad_eι]
    rcases anchInput_bounds hℓ hb jx jy π yes z hz e' with h0 | ⟨hlo, hhi⟩
    · left; exact h0
    · right
      refine ⟨hlo, hhi.trans ?_⟩
      have : 2 * m ^ 2 = 4 * m ^ 5 * (1 / (2 * m ^ 3)) := by field_simp; ring
      rw [this]
      gcongr
  · left
    exact pad_zero h _ e (fun e' he' => he ⟨e', he'⟩)

end WeightedSpectralSketch.LowerBound.MainAux




namespace WeightedSpectralSketch.LowerBound.MainAux

/-- block size `b = (10⁸+1)t + 1` -/
def bb (t : ℕ) : ℕ := t + 10 ^ 8 * t + 1
/-- number of blocks `ℓ = 10⁷ b⁴` -/
def ll (t : ℕ) : ℕ := 10 ^ 7 * bb t ^ 4
/-- number of vertices `n = 2 ℓ b` -/
def nn (t : ℕ) : ℕ := 2 * (ll t * bb t)

lemma dim_large {t n : ℕ} (ht : 0 < t) (h : nn t ≤ n) (N : ℕ) (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : LinearSketch (Fin n) N Ω)
    (hS : ∀ w : EdgeSlot (Fin n) → ℝ, RatioAdmissible (4 * (n : ℝ) ^ 5) w →
      (99 / 100 : ℝ≥0∞) ≤ successProb P S (1 / 100) w) :
    ((nn t : ℕ) : ℝ) * (t : ℝ) / 10 ^ 12 < N := by
  by_contra hN
  push Not at hN
  have hb2 : 2 ≤ bb t := by unfold bb; omega
  have hℓpos : 0 < ll t := by unfold ll; positivity
  have : NeZero (ll t) := ⟨hℓpos.ne'⟩
  have hℓ2 : 2 ≤ ll t := by
    unfold ll
    have : 1 ≤ bb t ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  have hℓe : Even (ll t) := ⟨5 * 10 ^ 6 * bb t ^ 4, by unfold ll; ring⟩
  have hcard : Fintype.card (Fin (nn t)) = 2 * (ll t * bb t) := by rw [Fintype.card_fin]; rfl
  let jx : Fin (bb t) := ⟨bb t - 1, by omega⟩
  have hlev := fun ω => core_bound (t := t) (ℓ := ll t) (b := bb t) ht rfl rfl hcard jx jx rfl rfl
    (Matrix.of ((restrictSketch h S).A ω)) hN
  refine anchored_reduction hb2 hℓ2 hℓe hcard jx jx P (restrictSketch h S) hlev ?_
  rintro w ⟨π, yes, z, hz, rfl⟩
  calc (99 / 100 : ℝ≥0∞) ≤ successProb P S (1 / 100) (pad h (anchInput (ll t) (bb t) jx jx π yes z)) :=
        hS _ (pad_anchInput_admissible h rfl hℓ2 (le_trans (by norm_num) hb2) jx jx π yes z hz)
    _ ≤ _ := successProb_restrict h P S _ _

lemma nn_succ_le (t : ℕ) (ht : 1 ≤ t) : nn (t + 1) ≤ 32 * nn t := by
  have hb : bb (t + 1) ≤ 2 * bb t := by unfold bb; nlinarith
  have h5 : bb (t + 1) ^ 5 ≤ (2 * bb t) ^ 5 := Nat.pow_le_pow_left hb 5
  unfold nn ll
  have e1 : 2 * (10 ^ 7 * bb (t + 1) ^ 4 * bb (t + 1)) = 2 * 10 ^ 7 * bb (t + 1) ^ 5 := by ring
  have e2 : 32 * (2 * (10 ^ 7 * bb t ^ 4 * bb t)) = 2 * 10 ^ 7 * (2 * bb t) ^ 5 := by ring
  rw [e1, e2]
  exact Nat.mul_le_mul_left _ h5

/-- the constant `c⁵` -/
noncomputable def K5 : ℝ := (1 / 10 ^ 60) / (32 ^ 6 * (2 * 10 ^ 7) * (10 ^ 8 + 2) ^ 5)

lemma final_ineq {t n : ℕ} (ht : 1 ≤ t) (hn : n < nn (t + 1)) {N : ℝ}
    (hN : ((nn t : ℕ) : ℝ) * (t : ℝ) / 10 ^ 12 < N) :
    K5 ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((6 : ℝ) / 5) ≤ N := by
  have hK0 : 0 < K5 := by unfold K5; positivity
  set T : ℝ := (t : ℝ)
  set B : ℝ := ((bb t : ℕ) : ℝ)
  set M : ℝ := ((nn t : ℕ) : ℝ)
  have hT1 : (1 : ℝ) ≤ T := by simp only [T]; exact_mod_cast ht
  have hBdef : B = T + 10 ^ 8 * T + 1 := by simp only [B, T, bb]; push_cast; ring
  have hMdef : M = 2 * 10 ^ 7 * B ^ 5 := by simp only [M, B, nn, ll]; push_cast; ring
  have hBT : B ≤ (10 ^ 8 + 2) * T := by rw [hBdef]; nlinarith
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have hn32 : (n : ℝ) ≤ 32 * M := by
    have : n ≤ 32 * nn t := le_trans hn.le (nn_succ_le t ht)
    simp only [M]; exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := by positivity
  clear_value T B M
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hX0 : 0 ≤ M * T / 10 ^ 12 := div_nonneg (mul_nonneg hM0 hT0) (by norm_num)
  have hlhs0 : 0 ≤ K5 ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((6 : ℝ) / 5) := by positivity
  have e1 : (K5 ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) = K5 := by
    rw [← Real.rpow_natCast (K5 ^ ((1 : ℝ) / 5)) 5, ← Real.rpow_mul hK0.le]; norm_num
  have e2 : ((n : ℝ) ^ ((6 : ℝ) / 5)) ^ (5 : ℕ) = (n : ℝ) ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((6 : ℝ) / 5)) 5, ← Real.rpow_mul hn0,
      ← Real.rpow_natCast (n : ℝ) 6]; norm_num
  have hpow : (K5 ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((6 : ℝ) / 5)) ^ 5 = K5 * (n : ℝ) ^ 6 := by
    rw [mul_pow, e1, e2]
  have key : K5 * (n : ℝ) ^ 6 ≤ (M * T / 10 ^ 12) ^ 5 := by
    have h1 : (n : ℝ) ^ 6 ≤ (32 * M) ^ 6 := pow_le_pow_left₀ hn0 hn32 6
    have h2 : B ^ 5 ≤ ((10 ^ 8 + 2) * T) ^ 5 := pow_le_pow_left₀ hB0 hBT 5
    have hK5 : K5 = (1 / 10 ^ 60) / (32 ^ 6 * (2 * 10 ^ 7) * (10 ^ 8 + 2) ^ 5) := rfl
    have ha : (0 : ℝ) < 32 := by norm_num
    have hc : (0 : ℝ) < 10 ^ 8 + 2 := by norm_num
    have hd : (0 : ℝ) < 2 * 10 ^ 7 := by norm_num
    generalize (32 : ℝ) = a at *
    generalize (10 : ℝ) ^ 8 + 2 = c at *
    generalize (2 : ℝ) * 10 ^ 7 = d at *
    rw [hK5]
    have hK0' : 0 ≤ (1 / 10 ^ 60) / (a ^ 6 * d * c ^ 5) := by positivity
    have hMle : M ≤ d * (c * T) ^ 5 := by rw [hMdef]; exact mul_le_mul_of_nonneg_left h2 hd.le
    have hM5 : 0 ≤ a ^ 6 * M ^ 5 := by positivity
    calc (1 / 10 ^ 60) / (a ^ 6 * d * c ^ 5) * (n : ℝ) ^ 6
        ≤ (1 / 10 ^ 60) / (a ^ 6 * d * c ^ 5) * (a * M) ^ 6 := mul_le_mul_of_nonneg_left h1 hK0'
      _ = (1 / 10 ^ 60) / (a ^ 6 * d * c ^ 5) * (a ^ 6 * M ^ 5 * M) := by ring
      _ ≤ (1 / 10 ^ 60) / (a ^ 6 * d * c ^ 5) * (a ^ 6 * M ^ 5 * (d * (c * T) ^ 5)) := by
          gcongr
      _ = (M * T / 10 ^ 12) ^ 5 := by field_simp
  have hle : K5 ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((6 : ℝ) / 5) ≤ M * T / 10 ^ 12 := by
    rw [← pow_le_pow_iff_left₀ hlhs0 hX0 (by norm_num : (5 : ℕ) ≠ 0), hpow]
    exact key
  exact le_trans hle hN.le

end WeightedSpectralSketch.LowerBound.MainAux

open WeightedSpectralSketch.LowerBound WeightedSpectralSketch.LowerBound.MainAux in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (N : ℕ) (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (S : LinearSketch (Fin n) N Ω),
      (∀ w : EdgeSlot (Fin n) → ℝ, RatioAdmissible (4 * (n : ℝ) ^ 5) w →
        (99 / 100 : ℝ≥0∞) ≤ successProb P S (1 / 100) w) →
      c * (n : ℝ) ^ ((6 : ℝ) / 5) ≤ N := by
  refine ⟨K5 ^ ((1 : ℝ) / 5), Real.rpow_pos_of_pos (by unfold K5; positivity) _, nn 1, ?_⟩
  intro n hn N Ω _ P _ S hS
  have h1 : 1 ≤ n := le_trans (by unfold nn ll bb; norm_num) hn
  set t := Nat.findGreatest (fun t => nn t ≤ n) n with ht_def
  have ht1 : 1 ≤ t := Nat.le_findGreatest h1 hn
  have htn : nn t ≤ n := Nat.findGreatest_spec (P := fun t => nn t ≤ n) h1 hn
  have hnext : n < nn (t + 1) := by
    by_contra hc
    push Not at hc
    by_cases htn' : t + 1 ≤ n
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self t) htn' hc
    · have : t + 1 ≤ nn (t + 1) := by
        unfold nn ll bb
        nlinarith [Nat.one_le_pow 4 (t + 1 + 10 ^ 8 * (t + 1) + 1) (by omega)]
      omega
  have key := dim_large (by omega) htn N Ω P S hS
  exact final_ineq ht1 hnext key
