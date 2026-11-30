-- Prove2me | solution 1 for DOPriorityQueue.Construction.Supplement.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-29T21:03:05.126155+00:00
-- url     : https://prove2.me/submissions/fcc4e621-9481-4622-8d3d-d747ae444b66

import Definitions.hex_fd.hex_23.Def_DOPriorityQueue_Construction_Supplement_Experiment

set_option autoImplicit false

section PrivacyInformationPacket
open scoped ENNReal

namespace DOPriorityQueue.Construction.Supplement

open SpanForestStream.Unrestricted

/-- Pointwise domination restricted to a single event. The event may be
infinite: the sums are nonnegative and all probabilities are finite. -/
theorem event_le_of_pointwise {α : Type} (p q : PMF α) (S : Set α) (r : ENNReal)
    (h : ∀ a ∈ S, p a ≤ r * q a) : probOf p S ≤ r * probOf q S := by
  classical
  rw [probOf, probOf, p.toOuterMeasure_apply, q.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases ha : a ∈ S
  · simpa only [Set.indicator_of_mem ha] using h a ha
  · simp [Set.indicator_of_notMem ha]

private theorem event_le_one {α : Type} (p : PMF α) (S : Set α) : probOf p S ≤ 1 := by
  classical
  rw [probOf, PMF.toOuterMeasure_apply, ← p.tsum_coe]
  exact ENNReal.tsum_le_tsum fun a => Set.indicator_le_self' (fun _ _ => bot_le) _

private theorem event_ne_top {α : Type} (p : PMF α) (S : Set α) : probOf p S ≠ ∞ :=
  ne_of_lt ((event_le_one p S).trans_lt ENNReal.one_lt_top)

def highLikelihood {α : Type} (p q : PMF α) (ε : ℝ) : Set α :=
  {a | ENNReal.ofReal (Real.exp (ε + 1)) * q a < p a}

/-- The event where the likelihood ratio exceeds `exp (ε+1)` has mass at
most `δ / (1-exp(-1))`. This is the threshold step in Eq. (11). -/
theorem highLikelihood_mass {α : Type} (p q : PMF α) (ε δ : ℝ) (hδ : 0 ≤ δ)
    (privacy : ∀ S : Set α, probOf p S ≤ ENNReal.ofReal (Real.exp ε) * probOf q S + ENNReal.ofReal δ) :
    probOf p (highLikelihood p q ε) ≤ ENNReal.ofReal (δ / (1 - Real.exp (-1))) := by
  let B := highLikelihood p q ε
  have hε : ∀ s : ℝ, 0 ≤ Real.exp s := fun s => (Real.exp_pos s).le
  have hE : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hcoef : 0 < 1 - Real.exp (-1) := sub_pos.mpr hE
  have hdom : probOf q B ≤ ENNReal.ofReal (Real.exp (-(ε + 1))) * probOf p B := by
    apply event_le_of_pointwise
    intro a ha
    have hh : ENNReal.ofReal (Real.exp (ε+1)) * q a < p a := ha
    have h := hh.le
    calc
      q a = ENNReal.ofReal (Real.exp (-(ε+1))) * (ENNReal.ofReal (Real.exp (ε+1)) * q a) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (hε _), ← Real.exp_add]
        simp
      _ ≤ _ := by gcongr
  have hp := privacy B
  have hfinite : ENNReal.ofReal (Real.exp ε) * probOf q B ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (event_ne_top q B)
  have hmain := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinite, ENNReal.ofReal_ne_top⟩) hp
  rw [ENNReal.toReal_add hfinite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal_mul _ _ (hε _),
    ENNReal.toReal_ofReal hδ] at hmain
  have hf := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (event_ne_top p B)) hdom
  rw [ENNReal.toReal_ofReal_mul _ _ (hε _)] at hf
  have hreduce : Real.exp ε * (probOf q B).toReal ≤ Real.exp (-1) * (probOf p B).toReal := by
    calc
      _ ≤ Real.exp ε * (Real.exp (-(ε+1)) * (probOf p B).toReal) :=
        mul_le_mul_of_nonneg_left hf (hε _)
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hout : (probOf p B).toReal ≤ δ / (1 - Real.exp (-1)) := by
    apply (le_div_iff₀ hcoef).2
    nlinarith only [hmain, hreduce]
  rw [← ENNReal.ofReal_toReal (event_ne_top p B)]
  exact ENNReal.ofReal_le_ofReal hout

/-- Pointwise contribution of the positive part of the log likelihood ratio.
Its sum controls ordinary KL and remains well defined at `p a = 0`. -/
noncomputable def posLogLikelihood {α : Type} (p q : PMF α) (a : α) : ENNReal :=
  p a * ENNReal.ofReal (Real.logb 2 ((p a).toReal / (q a).toReal))

private theorem log_term_le {α : Type} (p q : PMF α) (a : α) (r : ℝ) (hr : 0 ≤ r)
    (h : p a ≤ ENNReal.ofReal r * q a) :
    posLogLikelihood p q a ≤ p a * ENNReal.ofReal (Real.logb 2 r) := by
  by_cases hp : p a = 0
  · simp [posLogLikelihood, hp]
  have hq : q a ≠ 0 := by intro hz; exact hp (le_antisymm (by simpa [hz] using h) bot_le)
  have qpos : 0 < (q a).toReal := ENNReal.toReal_pos hq (q.apply_ne_top a)
  have ppos : 0 < (p a).toReal := ENNReal.toReal_pos hp (p.apply_ne_top a)
  have hbound := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (q.apply_ne_top a)) h
  rw [ENNReal.toReal_ofReal_mul _ _ hr] at hbound
  have hratio := (div_le_iff₀ qpos).2 hbound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ENNReal.ofReal_le_ofReal
    (Real.logb_le_logb_of_le (by norm_num) (div_pos ppos qpos) hratio)

/-- The priority-queue paper's single-coordinate information bound, in the
stronger form obtained by dropping all negative log-likelihood contributions. -/
theorem posLogLikelihood_le_gamma {α : Type} (p q : PMF α) (n : ℕ) (ε δ : ℝ)
    (hn : 1 ≤ n) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (privacy : ∀ S : Set α, probOf p S ≤ ENNReal.ofReal (Real.exp ε) * probOf q S + ENNReal.ofReal δ)
    (dom : ∀ a : α, p a ≤ ENNReal.ofReal (n : ℝ) * q a) :
    (∑' a, posLogLikelihood p q a) ≤ ENNReal.ofReal (gamma n ε δ) := by
  classical
  let B := highLikelihood p q ε
  let L : ℝ := (ε + 1) / Real.log 2
  let R : ℝ := Real.logb 2 n
  let d : ℝ := δ / (1 - Real.exp (-1))
  have hL : 0 ≤ L := div_nonneg (by linarith) (Real.log_nonneg (by norm_num))
  have hR : 0 ≤ R := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hd : 0 ≤ d := div_nonneg hδ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
  have hexp : Real.logb 2 (Real.exp (ε+1)) = L := by simp [Real.logb, L]
  have hbnd : ∀ a, posLogLikelihood p q a ≤
      ENNReal.ofReal L * p a + ENNReal.ofReal R * B.indicator p a := by
    intro a
    by_cases ha : a ∈ B
    · rw [Set.indicator_of_mem ha]
      exact (log_term_le p q a n (by positivity) (dom a)).trans
        (by simp only [R, mul_comm (p a)]; exact le_add_left (le_refl _))
    · have hnot : p a ≤ ENNReal.ofReal (Real.exp (ε+1)) * q a := le_of_not_gt ha
      rw [Set.indicator_of_notMem ha, mul_zero, add_zero]
      simpa only [hexp, mul_comm] using log_term_le p q a _ (Real.exp_pos _).le hnot
  calc
    _ ≤ ∑' a, (ENNReal.ofReal L * p a + ENNReal.ofReal R * B.indicator p a) := ENNReal.tsum_le_tsum hbnd
    _ = ENNReal.ofReal L + ENNReal.ofReal R * probOf p B := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, p.tsum_coe, mul_one,
        probOf, PMF.toOuterMeasure_apply]
    _ ≤ ENNReal.ofReal L + ENNReal.ofReal R * ENNReal.ofReal d := by
      gcongr
      exact highLikelihood_mass p q ε δ hδ privacy
    _ = _ := by
      rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_add hL (mul_nonneg hR hd)]
      congr 1
      dsimp [L, R, d, gamma]
      ring

/-- Average privacy inequalities using a common law over the outcomes of the
same suffix experiment. -/
theorem bind_privacy {ι α : Type} (u : PMF ι) (p q : ι → PMF α) (ε δ : ℝ)
    (h : ∀ i (A : Set α), probOf (p i) A ≤
      ENNReal.ofReal (Real.exp ε) * probOf (q i) A + ENNReal.ofReal δ) (A : Set α) :
    probOf (u.bind p) A ≤ ENNReal.ofReal (Real.exp ε) * probOf (u.bind q) A + ENNReal.ofReal δ := by
  simp only [probOf, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' i, u i * (ENNReal.ofReal (Real.exp ε) * (q i).toOuterMeasure A + ENNReal.ofReal δ) := by
      apply ENNReal.tsum_le_tsum
      intro i
      exact mul_le_mul_of_nonneg_left (h i A) (by positivity)
    _ = _ := by
      simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, u.tsum_coe, one_mul]
      congr 1
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun i => by ac_rfl

noncomputable def uniformMix {ι α : Type} [Fintype ι] [Nonempty ι] (q : ι → PMF α) : PMF α :=
  (PMF.uniformOfFintype ι).bind q

/-- Each row of a uniformly mixed finite channel is dominated by its marginal
with factor equal to the number of rows. -/
theorem row_le_uniformMix {ι α : Type} [Fintype ι] [Nonempty ι] (q : ι → PMF α)
    (i : ι) (a : α) : q i a ≤ ENNReal.ofReal (Fintype.card ι : ℝ) * uniformMix q a := by
  have hcard : (Fintype.card ι : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hfinite : (Fintype.card ι : ENNReal) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [ENNReal.ofReal_natCast, uniformMix, PMF.bind_apply]
  calc
    q i a = (Fintype.card ι : ENNReal) * ((PMF.uniformOfFintype ι) i * q i a) := by
      rw [PMF.uniformOfFintype_apply, ← mul_assoc, ENNReal.mul_inv_cancel hcard hfinite, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.le_tsum i) (by positivity)

/-- An experiment with admissible length and priorities is a valid history. -/
theorem experiment_valid {n T U : ℕ} (b : Fin n → ℕ) (X : Fin n → Fin n)
    (hT : 2 * n ≤ T) (hU : n ≤ U) : validHistory T U (experimentHistory b X) := by
  refine ⟨?_, ?_⟩
  · simpa only [experimentHistory, List.length_append, List.length_ofFn,
      List.length_replicate, two_mul] using hT
  · intro op mem
    rw [experimentHistory, List.mem_append] at mem
    rcases mem with h | h
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      obtain hindex := (X i).isLt
      constructor <;> omega
    · obtain rfl := (List.mem_replicate.mp h).2
      trivial

/-- Changing one priority is an insertion-neighbor change in the actual
experiment, including the complete suffix of extraction calls. -/
theorem experiment_insertionNeighbors {n : ℕ} (b : Fin n → ℕ) (X Y : Fin n → Fin n)
    (i : Fin n) (same : ∀ j, j ≠ i → X j = Y j) :
    insertionNeighbors (experimentHistory b X) (experimentHistory b Y) := by
  have form (Z : Fin n → Fin n) (j : ℕ) : (experimentHistory b Z)[j]? =
      if h : j < n then some (.insert ((Z ⟨j,h⟩).val+1) (b ⟨j,h⟩))
      else if j - n < n then some .extractMin else none := by
    by_cases hj : j < n
    · simp [experimentHistory, List.getElem?_append, hj]
    · simp [experimentHistory, List.getElem?_append, hj, List.getElem?_replicate]
  refine ⟨⟨by simp [experimentHistory], ⟨i.val, ?_⟩⟩, ?_⟩
  · intro j hj
    rw [form, form]
    split
    · rename_i hb
      have hi : (⟨j,hb⟩ : Fin n) ≠ i := fun hh => hj (congrArg Fin.val hh)
      rw [same _ hi]
    · rfl
  · intro j
    rw [form, form]
    by_cases hj : j < n
    · simp [hj]
    · by_cases hk : j - n < n <;> simp [hj, hk]

/-- For a fixed prefix and a common independently sampled suffix, comparing a
single priority to its uniform mixture incurs at most the paper's `gamma`. -/
theorem averaged_priority_information {n T U w : ℕ} (K : TraceKernel w) (b : Fin n → ℕ)
    (ε δ : ℝ) (hn : 1 ≤ n) (hT : 2*n ≤ T) (hU : n ≤ U) (privacy : insertionDO K T U ε δ)
    {σ : Type} (u : PMF σ) (i : Fin n) (X : Fin n → σ → Fin n → Fin n)
    (same : ∀ x y s j, j ≠ i → X x s j = X y s j) (x : Fin n) :
    letI : Nonempty (Fin n) := ⟨x⟩
    let p := fun y => u.bind fun s => K (experimentHistory b (X y s))
    (∑' v, posLogLikelihood (p x) (uniformMix p) v) ≤ ENNReal.ofReal (gamma n ε δ) := by
  letI : Nonempty (Fin n) := ⟨x⟩
  let p := fun y => u.bind fun s => K (experimentHistory b (X y s))
  have pairwise (y : Fin n) (A : Set (RAM.Trace w)) :
      probOf (p x) A ≤ ENNReal.ofReal (Real.exp ε) * probOf (p y) A + ENNReal.ofReal δ := by
    apply bind_privacy
    intro s S
    exact privacy.2.2.2 _ _ (experiment_valid b _ hT hU) (experiment_valid b _ hT hU)
      (experiment_insertionNeighbors b _ _ i (same x y s)) S
  change (∑' v, posLogLikelihood (p x) (uniformMix p) v) ≤ _
  apply posLogLikelihood_le_gamma _ _ n ε δ hn privacy.1 privacy.2.1
  · intro A
    unfold uniformMix
    rw [← PMF.bind_const (PMF.uniformOfFintype (Fin n)) (p x)]
    exact bind_privacy _ _ _ ε δ pairwise A
  · intro v
    simpa only [Fintype.card_fin] using row_le_uniformMix p x v

/-- The positive log coefficient, with the base-two logarithm and the
null-fiber convention inherited from the PMF likelihood definition. -/
noncomputable def posLogRatio {α : Type} (p q : PMF α) (a : α) : ENNReal :=
  ENNReal.ofReal (Real.logb 2 ((p a).toReal / (q a).toReal))

theorem posLogLikelihood_triangle {α : Type} (p q r : PMF α) (a : α)
    (hq : p a ≠ 0 → q a ≠ 0) (hr : q a ≠ 0 → r a ≠ 0) :
    posLogLikelihood p r a ≤ posLogLikelihood p q a + p a * posLogRatio q r a := by
  by_cases hp : p a = 0
  · simp [posLogLikelihood, hp]
  have ppos := ENNReal.toReal_pos hp (p.apply_ne_top a)
  have qpos := ENNReal.toReal_pos (hq hp) (q.apply_ne_top a)
  have rpos := ENNReal.toReal_pos (hr (hq hp)) (r.apply_ne_top a)
  have eq : (p a).toReal / (r a).toReal =
      ((p a).toReal / (q a).toReal) * ((q a).toReal / (r a).toReal) := by
    field_simp
  unfold posLogLikelihood posLogRatio
  rw [eq, Real.logb_mul (div_pos ppos qpos).ne' (div_pos qpos rpos).ne', ← mul_add]
  exact mul_le_mul_of_nonneg_left ENNReal.ofReal_add_le (by positivity)

noncomputable def weightedInfo {ι α : Type} (u : PMF ι) (f : ι → PMF α) (q : PMF α) : ENNReal :=
  ∑' i, u i * ∑' a, posLogLikelihood (f i) q a

/-- If a row has a positive weight, its support embeds in the mixture. -/
theorem row_support_bind {ι α : Type} (u : PMF ι) (f : ι → PMF α) (i : ι) (a : α)
    (hi : u i ≠ 0) (ha : f i a ≠ 0) : u.bind f a ≠ 0 := by
  have hle : u i * f i a ≤ u.bind f a := by
    rw [PMF.bind_apply]
    exact ENNReal.le_tsum i
  intro hz
  rw [hz, le_zero_iff] at hle
  exact (mul_ne_zero hi ha) hle

/-- Average the likelihood-ratio factorization over a common intermediate law.
This accounts for all rows and outputs, including null fibers. -/
theorem weightedInfo_bind_triangle {ι α : Type} (u : PMF ι) (f : ι → PMF α)
    (r : PMF α) (h : ∀ a, u.bind f a ≠ 0 → r a ≠ 0) :
    weightedInfo u f r ≤ weightedInfo u f (u.bind f) + (∑' a, posLogLikelihood (u.bind f) r a) := by
  unfold weightedInfo
  have hExtra : (∑' i, u i * ∑' a, f i a * posLogRatio (u.bind f) r a) =
      ∑' a, posLogLikelihood (u.bind f) r a := by
    simp only [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro a
    change (∑' i, u i * (f i a * posLogRatio (u.bind f) r a)) = _
    simp only [← mul_assoc, ENNReal.tsum_mul_right, posLogLikelihood, posLogRatio, PMF.bind_apply]
  calc
    _ ≤ ∑' i, u i * ∑' a,
        (posLogLikelihood (f i) (u.bind f) a + f i a * posLogRatio (u.bind f) r a) := by
      apply ENNReal.tsum_le_tsum
      intro i
      by_cases hi : u i = 0
      · simp [hi]
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact ENNReal.tsum_le_tsum fun a =>
          posLogLikelihood_triangle (f i) (u.bind f) r a (row_support_bind u f i a hi) (h a)
    _ = _ := by simp only [ENNReal.tsum_add, mul_add, hExtra]

theorem positiveInfo_self {α : Type} (p : PMF α) (a : α) : posLogLikelihood p p a = 0 := by
  by_cases h : p a = 0
  · simp [h, posLogLikelihood]
  · have hv := ENNReal.toReal_pos h (p.apply_ne_top a)
    simp [posLogLikelihood, div_self hv.ne']

private theorem uniform_map_equiv {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (e : ι ≃ κ) : (PMF.uniformOfFintype ι).map e = PMF.uniformOfFintype κ := by
  classical
  ext y
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp only [Equiv.apply_symm_apply, if_true, PMF.uniformOfFintype_apply, Fintype.card_congr e]
  · intro x hx
    have hn : y ≠ e x := by intro hh; exact hx (by rw [hh, e.symm_apply_apply])
    simp [hn]

private theorem prod_uniform {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] :
    (PMF.uniformOfFintype ι).bind (fun i => (PMF.uniformOfFintype κ).map (fun j => (i,j))) =
      PMF.uniformOfFintype (ι × κ) := by
  classical
  apply PMF.ext
  rintro ⟨x, y⟩
  rw [PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.mul_inv]
    · intro j hj
      simp [Ne.symm hj]
  · intro i hi
    rw [PMF.map_apply]
    have hn (j : κ) : ((x,y) : ι × κ) ≠ (i,j) := fun h => hi (congrArg Prod.fst h).symm
    simp only [hn, if_false, tsum_zero, mul_zero]

/-- A uniform tuple is generated by an independent uniform head and tail. -/
theorem uniform_cons {ι : Type} [Fintype ι] [Nonempty ι] (k : ℕ) :
    (PMF.uniformOfFintype ι).bind (fun i => (PMF.uniformOfFintype (Fin k → ι)).map (Fin.cons i)) =
      PMF.uniformOfFintype (Fin (k+1) → ι) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => ι)
  rw [← uniform_map_equiv e, ← prod_uniform, PMF.map_bind]
  congr 1
  funext i
  rw [PMF.map_comp]
  rfl

private theorem score_bind {ι α : Type} (u : PMF ι) (f : ι → PMF α) (score : α → ENNReal) :
    (∑' a, u.bind f a * score a) = ∑' i, u i * ∑' a, f i a * score a := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro i
  apply tsum_congr
  intro a
  exact mul_assoc _ _ _

private theorem score_map {ι α : Type} (u : PMF ι) (f : ι → α) (score : α → ENNReal) :
    (∑' a, u.map f a * score a) = ∑' i, u i * score (f i) := by
  rw [PMF.map, score_bind]
  apply tsum_congr
  intro i
  simp [PMF.pure_apply, ite_mul]

private theorem weightedInfo_cons {α ι : Type} [Fintype ι] [Nonempty ι]
    (k : ℕ) (f : (Fin (k+1) → ι) → PMF α) (q : PMF α) :
    weightedInfo (PMF.uniformOfFintype (Fin (k+1) → ι)) f q =
      ∑' i, (PMF.uniformOfFintype ι) i *
        weightedInfo (PMF.uniformOfFintype (Fin k → ι)) (fun t => f (Fin.cons i t)) q := by
  unfold weightedInfo
  rw [← uniform_cons (ι := ι) k, score_bind]
  apply tsum_congr
  intro i
  rw [score_map]

private theorem uniformMix_cons {α ι : Type} [Fintype ι] [Nonempty ι]
    (k : ℕ) (f : (Fin (k+1) → ι) → PMF α) :
    uniformMix f = uniformMix (fun i : ι => uniformMix fun t => f (Fin.cons i t)) := by
  unfold uniformMix
  rw [← uniform_cons (ι := ι) k, PMF.bind_bind]
  congr 1
  funext i
  rw [PMF.bind_map]
  rfl

/-- One-coordinate replacement privacy for channels on a uniform priority vector. -/
def coordinatePrivacy {n k : ℕ} {α : Type} (f : (Fin k → Fin n) → PMF α) (ε δ : ℝ) : Prop :=
  ∀ (i : Fin k) (x y : Fin k → Fin n), (∀ j, j ≠ i → x j = y j) →
    ∀ A : Set α, probOf (f x) A ≤ ENNReal.ofReal (Real.exp ε) * probOf (f y) A + ENNReal.ofReal δ

private theorem uniform_channel_information {α : Type} {n : ℕ} [Nonempty (Fin n)]
    (f : Fin n → PMF α) (ε δ : ℝ) (hn : 1 ≤ n) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (h : ∀ x y (A : Set α), probOf (f x) A ≤
      ENNReal.ofReal (Real.exp ε) * probOf (f y) A + ENNReal.ofReal δ) :
    weightedInfo (PMF.uniformOfFintype (Fin n)) f (uniformMix f) ≤ ENNReal.ofReal (gamma n ε δ) := by
  have perRow (x : Fin n) : (∑' a, posLogLikelihood (f x) (uniformMix f) a) ≤
      ENNReal.ofReal (gamma n ε δ) := by
    apply posLogLikelihood_le_gamma _ _ n ε δ hn hε hδ
    · intro A
      unfold uniformMix
      rw [← PMF.bind_const (PMF.uniformOfFintype (Fin n)) (f x)]
      exact bind_privacy _ _ _ ε δ (h x) A
    · intro a
      simpa only [Fintype.card_fin] using row_le_uniformMix f x a
  unfold weightedInfo
  calc
    _ ≤ ∑' x : Fin n, (PMF.uniformOfFintype (Fin n)) x * ENNReal.ofReal (gamma n ε δ) :=
      ENNReal.tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (perRow i) (by positivity)
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- A length-k priority vector leaks at most k times the single-coordinate
bound, even after dropping all negative log-likelihood contributions. -/
theorem uniform_vector_information {α : Type} {n : ℕ} [Nonempty (Fin n)]
    (ε δ : ℝ) (hn : 1 ≤ n) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ∀ k : ℕ, ∀ f : (Fin k → Fin n) → PMF α, coordinatePrivacy f ε δ →
      weightedInfo (PMF.uniformOfFintype (Fin k → Fin n)) f (uniformMix f) ≤
        (k : ENNReal) * ENNReal.ofReal (gamma n ε δ) := by
  intro k
  induction k with
  | zero =>
    intro f _
    let x : Fin 0 → Fin n := Fin.elim0
    have he : f = fun _ => f x := funext fun y => congrArg f (Subsingleton.elim y x)
    conv_lhs => rw [he]
    simp [weightedInfo, uniformMix, PMF.bind_const, positiveInfo_self]
  | succ k ih =>
    intro f hf
    let u := PMF.uniformOfFintype (Fin n)
    let tail := PMF.uniformOfFintype (Fin k → Fin n)
    let row (i : Fin n) := fun t : Fin k → Fin n => f (Fin.cons i t)
    let middle (i : Fin n) := uniformMix (row i)
    let r := uniformMix middle
    let G := ENNReal.ofReal (gamma n ε δ)
    have hhead (i j : Fin n) (A : Set α) : probOf (middle i) A ≤
        ENNReal.ofReal (Real.exp ε) * probOf (middle j) A + ENNReal.ofReal δ := by
      apply bind_privacy tail (row i) (row j) ε δ _ A
      intro t S
      apply hf 0 (Fin.cons i t) (Fin.cons j t) _ S
      intro p hp
      exact Fin.cases (fun he => (he rfl).elim) (fun q _ => by simp) p hp
    have htail (i : Fin n) : coordinatePrivacy (row i) ε δ := by
      intro j x y hs S
      apply hf j.succ (Fin.cons i x) (Fin.cons i y) _ S
      intro p hp
      refine Fin.cases (fun _ => by simp) (fun z h => ?_) p hp
      simpa using hs z (fun he => h (congrArg Fin.succ he))
    have hrow (i : Fin n) : weightedInfo tail (row i) (middle i) ≤ (k : ENNReal) * G :=
      ih (row i) (htail i)
    have hout (i : Fin n) : weightedInfo tail (row i) r ≤
        (k : ENNReal) * G + (∑' a, posLogLikelihood (middle i) r a) := by
      refine (weightedInfo_bind_triangle tail (row i) r (fun a ha => ?_)).trans ?_
      · exact row_support_bind u middle i a ((PMF.mem_support_iff u i).mp (PMF.mem_support_uniformOfFintype i)) ha
      · exact add_le_add (hrow i) le_rfl
    rw [uniformMix_cons, weightedInfo_cons]
    change (∑' i, u i * weightedInfo tail (row i) r) ≤ ((k+1 : ℕ) : ENNReal) * G
    calc
      _ ≤ ∑' i, u i * ((k : ENNReal) * G + ∑' a, posLogLikelihood (middle i) r a) :=
        ENNReal.tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (hout i) (by positivity)
      _ = (k : ENNReal) * G + weightedInfo u middle r := by
        rw [weightedInfo]
        simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, u.tsum_coe, one_mul]
      _ ≤ (k : ENNReal) * G + G := by
        gcongr
        exact uniform_channel_information middle ε δ hn hε hδ hhead
      _ = _ := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

end DOPriorityQueue.Construction.Supplement
end PrivacyInformationPacket

section PermutationFibersPacket
open scoped ENNReal

namespace DOPriorityQueue.Construction.Supplement

private theorem stable_len {n : ℕ} (x : Fin n → Fin n) : (stablePermutation x).length = n := by
  simp [stablePermutation]

private def sortedIndex {n : ℕ} (x : Fin n → Fin n) (i : Fin n) : Fin n :=
  (stablePermutation x)[i.val]'(by rw [stable_len]; exact i.isLt)

private theorem sortedIndex_surj {n : ℕ} (x : Fin n → Fin n) : Function.Surjective (sortedIndex x) := by
  intro j
  have hj : j ∈ stablePermutation x := by simp [stablePermutation, List.mem_finRange]
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem hj
  exact ⟨⟨i, stable_len x ▸ hi⟩, eq⟩

private theorem sortedIndex_of_perm_eq {n : ℕ} {x y : Fin n → Fin n}
    (h : stablePermutation x = stablePermutation y) : sortedIndex x = sortedIndex y := by
  funext i
  unfold sortedIndex
  congr

private theorem sorted_priority_mono {n : ℕ} (x : Fin n → Fin n) :
    Monotone (fun i => (x (sortedIndex x i)).val) := by
  let rel (a b : Fin n) := decide ((x a).val < (x b).val ∨ (x a = x b ∧ a.val ≤ b.val))
  have htrans (a b c : Fin n) (hab : rel a b) (hbc : rel b c) : rel a c := by
    simp only [rel, decide_eq_true_eq] at hab hbc ⊢
    rcases hab with h | ⟨e, h⟩ <;> rcases hbc with hr | ⟨er, hr⟩
    · exact Or.inl (h.trans hr)
    · exact Or.inl (er ▸ h)
    · exact Or.inl (e.symm ▸ hr)
    · exact Or.inr ⟨e.trans er, h.trans hr⟩
  have htotal (a b : Fin n) : rel a b || rel b a := by
    simp only [rel, Bool.or_eq_true, decide_eq_true_eq]
    have h1 : a.val ≤ b.val ∨ b.val ≤ a.val := le_total _ _
    rcases lt_trichotomy (x a).val (x b).val with hl | he | hg
    · exact Or.inl (Or.inl hl)
    · have h : x a = x b := Fin.ext he
      exact h1.elim (fun hi => Or.inl (Or.inr ⟨h,hi⟩)) (fun hi => Or.inr (Or.inr ⟨h.symm,hi⟩))
    · exact Or.inr (Or.inl hg)
  have hs : (stablePermutation x).Pairwise (fun i j => rel i j = true) := by
    have h : stablePermutation x = (List.finRange n).mergeSort rel := by
      simp only [stablePermutation, rel, Fin.val_inj]
    rw [h]
    exact List.pairwise_mergeSort htrans htotal _
  intro i j hij
  rcases lt_or_eq_of_le hij with hi | rfl
  · have h := List.pairwise_iff_getElem.mp hs i.val j.val
      (by rw [stable_len]; exact i.isLt) (by rw [stable_len]; exact j.isLt) hi
    change rel (sortedIndex x i) (sortedIndex x j) = true at h
    simp only [rel, decide_eq_true_eq] at h
    exact h.elim Nat.le_of_lt (fun h => le_of_eq (congrArg Fin.val h.1))
  · exact le_rfl

private def rankPositions {n : ℕ} (x : Fin n → Fin n) (i : Fin n) : Fin (2*n) :=
  ⟨(x (sortedIndex x i)).val + i.val, by have := (x (sortedIndex x i)).isLt; have := i.isLt; omega⟩

private theorem rankPositions_strict {n : ℕ} (x : Fin n → Fin n) : StrictMono (rankPositions x) := by
  intro i j hij
  have h := sorted_priority_mono x hij.le
  exact Nat.add_lt_add_of_le_of_lt h hij

private def rankCode {n : ℕ} (x : Fin n → Fin n) : Finset (Fin (2*n)) :=
  Finset.univ.image (rankPositions x)

/-- The preimage of any fixed permutation in the experiment injects into
subsets of the `2n` possible order-statistic positions. -/
theorem stablePermutation_fiber_card {n : ℕ} (π : List (Fin n)) :
    ((Finset.univ : Finset (Fin n → Fin n)).filter (fun x => stablePermutation x = π)).card ≤ 2^(2*n) := by
  classical
  let s := (Finset.univ : Finset (Fin n → Fin n)).filter (fun x => stablePermutation x = π)
  let f : {x : Fin n → Fin n // stablePermutation x = π} → Finset (Fin (2*n)) := fun x => rankCode x.1
  have hf : Function.Injective f := by
    intro x y he
    have same : stablePermutation x.1 = stablePermutation y.1 := x.2.trans y.2.symm
    let image := rankCode x.1
    have hcard : image.card = n := by
      rw [show image = Finset.univ.image (rankPositions x.1) by rfl,
        Finset.card_image_of_injective _ (rankPositions_strict x.1).injective, Finset.card_univ, Fintype.card_fin]
    have hmemX i : rankPositions x.1 i ∈ image := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hmemY i : rankPositions y.1 i ∈ image := by
      rw [show image = rankCode y.1 from he]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hpos := (Finset.orderEmbOfFin_unique hcard hmemX (rankPositions_strict x.1)).trans
      (Finset.orderEmbOfFin_unique hcard hmemY (rankPositions_strict y.1)).symm
    apply Subtype.ext
    funext j
    obtain ⟨i, rfl⟩ := sortedIndex_surj x.1 j
    have hi := congrArg Fin.val (congrFun hpos i)
    change (x.1 (sortedIndex x.1 i)).val + i.val = (y.1 (sortedIndex y.1 i)).val + i.val at hi
    rw [sortedIndex_of_perm_eq same] at hi
    rw [sortedIndex_of_perm_eq same]
    exact Fin.ext (Nat.add_right_cancel hi)
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_of_subtype s (fun y => by simp [s]), Fintype.card_finset, Fintype.card_fin] at hcard
  exact hcard

end DOPriorityQueue.Construction.Supplement
end PermutationFibersPacket

section ConditionalEntropyPacket
open scoped ENNReal Classical

namespace DOPriorityQueue.Construction.Supplement
open SpanForestStream.Unrestricted

-- Reused from the independently checked fixed-trace routing packet.
theorem entropyBits_le_log_card {α : Type} (p : PMF α) (S : Finset α)
    (hs : ∀ a ∈ p.support, a ∈ S) :
    entropyBits p ≤ ENNReal.ofReal (Real.logb 2 S.card) := by
  classical
  have hz {a : α} (ha : a ∉ S) : p a = 0 :=
    by_contra fun hn => ha (hs a ((PMF.mem_support_iff p a).mpr hn))
  have htotal : (∑ a ∈ S, p a) = 1 :=
    (tsum_eq_sum (fun _ h => hz h)).symm.trans p.tsum_coe
  have hreal : (∑ a ∈ S, (p a).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), htotal, ENNReal.toReal_one]
  have hnonempty : S.Nonempty := by
    obtain ⟨a, ha⟩ := p.support_nonempty
    exact ⟨a, hs a ha⟩
  have hk : (0 : ℝ) < S.card := by
    exact_mod_cast hnonempty.card_pos
  have hweights : (∑ _a ∈ S, ((S.card : ℝ)⁻¹)) = 1 := by
    simp [hk.ne']
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := S)
    (w := fun _ => (S.card : ℝ)⁻¹) (p := fun a => (p a).toReal)
    (fun _ _ => inv_nonneg.mpr hk.le) hweights (fun a _ => ENNReal.toReal_nonneg (a := p a))
  simp only [smul_eq_mul, ← Finset.mul_sum, hreal, mul_one] at hj
  have hsum : (∑ a ∈ S, Real.negMulLog (p a).toReal) ≤ Real.log S.card := by
    rw [Real.negMulLog, Real.log_inv, neg_mul_neg] at hj
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr hk)).mp (by simpa [mul_comm] using hj)
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hterm (a : α) :
      -((p a).toReal * Real.logb 2 (p a).toReal) = Real.negMulLog (p a).toReal / Real.log 2 := by
    unfold Real.logb Real.negMulLog
    ring
  unfold entropyBits
  simp only [hterm]
  rw [tsum_eq_sum (s := S) (fun a ha => by simp [hz ha])]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ =>
    div_nonneg (Real.negMulLog_nonneg ENNReal.toReal_nonneg (by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a))) hlog.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Finset.sum_div, Real.logb]
  exact div_le_div_of_nonneg_right hsum hlog.le


noncomputable def surprisal (s : ENNReal) : ENNReal := ENNReal.ofReal (- Real.logb 2 s.toReal)

private theorem entropy_weight (p : ENNReal) (ht : p ≠ ∞) :
    ENNReal.ofReal (-(p.toReal * Real.logb 2 p.toReal)) = p * surprisal p := by
  unfold surprisal
  rw [show -(p.toReal * Real.logb 2 p.toReal) = p.toReal * (-Real.logb 2 p.toReal) by ring,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht]

private theorem entropy_eq_weighted {α : Type} (p : PMF α) :
    entropyBits p = ∑' x, p x * surprisal (p x) :=
  tsum_congr fun x => entropy_weight (p x) (p.apply_ne_top x)

private theorem map_mass_event {α β : Type} (p : PMF α) (g : α → β) (y : β) :
    (p.map g) y = probOf p {x | g x = y} := by
  rw [← (p.map g).toOuterMeasure_apply_singleton y, PMF.toOuterMeasure_map_apply]
  rfl

private theorem condOn_mass {α : Type} (p : PMF α) (S : Set α) (h : probOf p S ≠ 0) (x : α) :
    condOn p S x = S.indicator p x / probOf p S := by
  classical
  have he : ∃ y ∈ S, y ∈ p.support := by
    by_contra hn
    apply h
    refine (p.toOuterMeasure_apply_eq_zero_iff S).2 ?_
    exact Set.disjoint_left.mpr fun y hy hS => hn ⟨y,hS,hy⟩
  rw [condOn, dif_pos he, PMF.filter_apply, probOf, PMF.toOuterMeasure_apply, div_eq_mul_inv]

private theorem condOn_fiber_mass {α β : Type} (p : PMF α) (g : α → β) (y : β)
    (hy : (p.map g) y ≠ 0) (x : α) :
    condOn p {z | g z = y} x = if g x = y then p x / (p.map g) y else 0 := by
  classical
  rw [map_mass_event] at hy ⊢
  rw [condOn_mass p _ hy x]
  by_cases he : g x = y <;> simp [he]

private theorem toReal_div_pos_eq {p q : ENNReal} (hp : p ≠ 0) (hpfin : p ≠ ∞)
    (hq : q ≠ 0) (hqfin : q ≠ ∞) (hle : p ≤ q) :
    0 < (p / q).toReal ∧ (p / q).toReal ≤ 1 := by
  rw [ENNReal.toReal_div]
  refine ⟨div_pos (ENNReal.toReal_pos hp hpfin) (ENNReal.toReal_pos hq hqfin), ?_⟩
  exact (div_le_one (ENNReal.toReal_pos hq hqfin)).2 (ENNReal.toReal_mono hqfin hle)

private theorem entropy_grouped {α β : Type} (p : PMF α) (g : α → β) :
    entropyBits p = entropyBits (p.map g) +
      ∑' y, (p.map g) y * entropyBits (condOn p {x | g x = y}) := by
  classical
  let q := p.map g
  let c (y : β) := condOn p {x | g x = y}
  have hpow (x : α) (h : p x ≠ 0) : p x * surprisal (p x) =
      p x * surprisal (q (g x)) + p x * surprisal (c (g x) x) := by
    have hp_le : p x ≤ q (g x) := by
      unfold q
      rw [PMF.map_apply]
      have hh := ENNReal.le_tsum (f := fun z => if g x = g z then p z else 0) x
      simpa only [eq_self, if_true] using hh
    have hq : q (g x) ≠ 0 := fun hz => h (le_zero_iff.mp (hz ▸ hp_le))
    have hc : c (g x) x = p x / q (g x) := by
      simpa only [eq_self, if_true] using condOn_fiber_mass p g (g x) hq x
    obtain ⟨hcpos,hcle⟩ := toReal_div_pos_eq h (p.apply_ne_top x) hq (q.apply_ne_top _) hp_le
    rw [← hc] at hcpos hcle
    have hqpos : 0 < (q (g x)).toReal := ENNReal.toReal_pos hq (q.apply_ne_top _)
    have hqle : (q (g x)).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one (g x))
    have hmul : (p x).toReal = (q (g x)).toReal * (c (g x) x).toReal := by
      rw [hc, ENNReal.toReal_div]
      field_simp
    unfold surprisal
    rw [← mul_add, ← ENNReal.ofReal_add (neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hqpos.le hqle))
      (neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hcpos.le hcle))]
    congr 2
    rw [hmul, Real.logb_mul hqpos.ne' hcpos.ne', neg_add]
  have hsplit (x : α) : p x * surprisal (p x) =
      p x * surprisal (q (g x)) + p x * surprisal (c (g x) x) := by
    by_cases h : p x = 0
    · simp [h]
    · exact hpow x h
  have hfirst : (∑' x, p x * surprisal (q (g x))) = entropyBits q := by
    rw [entropy_eq_weighted, score_map p g (fun y => surprisal (q y))]
  have hsecond : (∑' x, p x * surprisal (c (g x) x)) =
      ∑' y, q y * entropyBits (c y) := by
    simp only [entropy_eq_weighted, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro x
    rw [tsum_eq_single (g x)]
    · by_cases hq : q (g x) = 0
      · have hp : p x = 0 := by
          by_contra h
          exact ((PMF.mem_support_iff q _).mp
            ((PMF.mem_support_map_iff g p _).mpr ⟨x, (PMF.mem_support_iff p x).mpr h,rfl⟩)) hq
        simp [hq,hp]
      · have hc : c (g x) x = p x / q (g x) := by
          simpa only [eq_self, if_true] using condOn_fiber_mass p g (g x) hq x
        have hv : q (g x) * c (g x) x = p x := by
          rw [hc, div_eq_mul_inv]
          calc
            _ = p x * (q (g x) * (q (g x))⁻¹) := by ac_rfl
            _ = _ := by rw [ENNReal.mul_inv_cancel hq (q.apply_ne_top _), mul_one]
        rw [← mul_assoc, hv]
    · intro y hy
      by_cases hq : q y = 0
      · simp [hq]
      · have hzero : c y x = 0 := by
          simpa only [if_neg (Ne.symm hy)] using condOn_fiber_mass p g y hq x
        simp [hzero]
  rw [entropy_eq_weighted]
  simp only [hsplit, ENNReal.tsum_add, hfirst, hsecond]
  rfl

/-- Entropy lost under a map is at most the log of its largest fiber size. -/
theorem entropy_map_fiber_bound {α β : Type} [Fintype α] (p : PMF α) (g : α → β) (B : ℕ)
    (hcard : ∀ y, ((Finset.univ : Finset α).filter (fun x => g x = y)).card ≤ B) :
    entropyBits p ≤ entropyBits (p.map g) + ENNReal.ofReal (Real.logb 2 B) := by
  classical
  let q := p.map g
  have hb (y : β) : q y * entropyBits (condOn p {x | g x = y}) ≤
      q y * ENNReal.ofReal (Real.logb 2 B) := by
    by_cases hq : q y = 0
    · simp [hq]
    · let S := (Finset.univ : Finset α).filter (fun x => g x = y)
      have hs : ∀ x ∈ (condOn p {x | g x = y}).support, x ∈ S := by
        intro x hx
        have hn := (PMF.mem_support_iff _ x).mp hx
        rw [condOn_fiber_mass p g y hq x] at hn
        by_cases he : g x = y <;> simp_all [S]
      obtain ⟨x,hx⟩ := (condOn p {x | g x = y}).support_nonempty
      have hS : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr ⟨x,hs x hx⟩
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (entropyBits_le_log_card _ S hs).trans (ENNReal.ofReal_le_ofReal
        (Real.logb_le_logb_of_le (by norm_num) hS (by exact_mod_cast hcard y)))
  rw [entropy_grouped p g]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑' y, q y * ENNReal.ofReal (Real.logb 2 B) := ENNReal.tsum_le_tsum hb
    _ = _ := by rw [ENNReal.tsum_mul_right, q.tsum_coe, one_mul]

noncomputable def jointChannel {ι α : Type} (u : PMF ι) (f : ι → PMF α) : PMF (ι × α) :=
  u.bind fun i => (f i).map fun a => (i,a)

private theorem jointChannel_mass {ι α : Type} (u : PMF ι) (f : ι → PMF α) (i : ι) (a : α) :
    jointChannel u f (i,a) = u i * f i a := by
  classical
  rw [jointChannel, PMF.bind_apply, tsum_eq_single i]
  · rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro z hz
      simp [Ne.symm hz]
  · intro j hj
    rw [PMF.map_apply]
    have nh (z : α) : (i,a) ≠ (j,z) := fun h => hj (congrArg Prod.fst h).symm
    simp only [nh, if_false, tsum_zero, mul_zero]

private theorem jointChannel_snd {ι α : Type} (u : PMF ι) (f : ι → PMF α) :
    (jointChannel u f).map Prod.snd = u.bind f := by
  unfold jointChannel
  rw [PMF.map_bind]
  congr 1
  funext i
  rw [PMF.map_comp]
  exact PMF.map_id _

private theorem posterior_mass {ι α : Type} (u : PMF ι) (f : ι → PMF α) (v : α)
    (hv : u.bind f v ≠ 0) (i : ι) :
    condLaw (jointChannel u f) Prod.snd Prod.fst v i = (u i * f i v) / u.bind f v := by
  classical
  let j := jointChannel u f
  have hp : (j.map Prod.snd) v ≠ 0 := by simpa only [j, jointChannel_snd] using hv
  unfold condLaw
  rw [PMF.map_apply, ENNReal.tsum_prod', tsum_eq_single i]
  · simp only [if_true]
    rw [tsum_eq_single v]
    · rw [condOn_fiber_mass j Prod.snd v hp (i,v), if_pos rfl, jointChannel_snd, jointChannel_mass]
    · intro z hz
      rw [condOn_fiber_mass j Prod.snd v hp (i,z), if_neg hz]
  · intro k hk
    simp [Ne.symm hk]

/-- Lower bound the posterior entropy by the uniform prior entropy minus the
positive part of the average log likelihood ratio. -/
theorem uniform_posterior_entropy {ι α : Type} [Fintype ι] [Nonempty ι] (f : ι → PMF α) :
    let u := PMF.uniformOfFintype ι
    let q := uniformMix f
    let j := jointChannel u f
    ENNReal.ofReal (Real.logb 2 (Fintype.card ι)) ≤
      (∑' v, q v * entropyBits (condLaw j Prod.snd Prod.fst v)) + weightedInfo u f q := by
  let u := PMF.uniformOfFintype ι
  let q := uniformMix f
  let j := jointChannel u f
  let c := fun v => condLaw j Prod.snd Prod.fst v
  let L : ENNReal := ENNReal.ofReal (Real.logb 2 (Fintype.card ι))
  have point (v : α) (i : ι) : u i * f i v * L ≤
      q v * (c v i * surprisal (c v i)) + u i * posLogLikelihood (f i) q v := by
    have hi : u i ≠ 0 := (PMF.mem_support_iff u i).mp (PMF.mem_support_uniformOfFintype i)
    by_cases hf : f i v = 0
    · simp [hf]
    have hq : q v ≠ 0 := row_support_bind u f i v hi hf
    have hc := posterior_mass u f v hq i
    change c v i = u i * f i v / q v at hc
    have hmass : q v * c v i = u i * f i v := by
      rw [hc, div_eq_mul_inv]
      calc
        _ = (u i * f i v) * (q v * (q v)⁻¹) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hq (q.apply_ne_top v), mul_one]
    have hcnz : c v i ≠ 0 := by
      intro hz
      apply mul_ne_zero hi hf
      rw [← hmass, hz, mul_zero]
    have hcpos := ENNReal.toReal_pos hcnz ((c v).apply_ne_top i)
    have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hratio : (f i v).toReal / (q v).toReal = (Fintype.card ι : ℝ) * (c v i).toReal := by
      rw [hc, ENNReal.toReal_div, ENNReal.toReal_mul,
        show u i = (Fintype.card ι : ENNReal)⁻¹ from PMF.uniformOfFintype_apply i,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
      field_simp [hN.ne', (ENNReal.toReal_pos hq (q.apply_ne_top _)).ne']
    have heq : Real.logb 2 (Fintype.card ι) =
        -Real.logb 2 (c v i).toReal + Real.logb 2 ((f i v).toReal / (q v).toReal) := by
      rw [hratio, Real.logb_mul hN.ne' hcpos.ne']
      ring
    rw [← mul_assoc, hmass, posLogLikelihood, ← mul_assoc, ← mul_add, surprisal]
    dsimp only [L]
    rw [heq]
    exact mul_le_mul_of_nonneg_left ENNReal.ofReal_add_le (by positivity)
  change L ≤ (∑' v, q v * entropyBits (c v)) + weightedInfo u f q
  calc
    _ = ∑' v, ∑' i, u i * f i v * L := by
      simp only [ENNReal.tsum_mul_right, ← PMF.bind_apply, u.bind f |>.tsum_coe, one_mul]
    _ ≤ ∑' v, ∑' i, (q v * (c v i * surprisal (c v i)) + u i * posLogLikelihood (f i) q v) :=
      ENNReal.tsum_le_tsum fun v => ENNReal.tsum_le_tsum (point v)
    _ = _ := by
      simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, entropy_eq_weighted, weightedInfo]
      congr 1
      rw [ENNReal.tsum_comm]
      simp only [ENNReal.tsum_mul_left]

/-- The full residual entropy inequality for the live experiment model. -/
theorem residual_entropy_bound (n T U w : ℕ) (K : TraceKernel w) (b : Fin n → ℕ)
    (ε δ : ℝ) (hn : 2 ≤ n) (hT : 2*n ≤ T) (hU : n ≤ U)
    (hprivacy : insertionDO K T U ε δ) :
    ENNReal.ofReal ((n : ℝ) * (Real.logb 2 n - 2 - gamma n ε δ)) ≤ residualEntropy K b := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let ι := Fin n → Fin n
  let u := PMF.uniformOfFintype ι
  let f : ι → PMF (RAM.Trace w) := fun X => K (experimentHistory b X)
  let q := uniformMix f
  let j := jointChannel u f
  have hj : experimentLaw K b = j := rfl
  let c := fun v => condLaw j Prod.snd Prod.fst v
  have hpriv : coordinatePrivacy f ε δ := by
    intro i X Y hs A
    exact hprivacy.2.2.2 _ _ (experiment_valid b _ hT hU) (experiment_valid b _ hT hU)
      (experiment_insertionNeighbors b X Y i hs) A
  have info := uniform_vector_information (n := n) ε δ (by omega) hprivacy.1 hprivacy.2.1 n f hpriv
  have hprior := uniform_posterior_entropy f
  have hcard : Fintype.card ι = n^n := by simp [ι]
  rw [hcard, Nat.cast_pow, Real.logb_pow] at hprior
  have hcover v : condLaw j Prod.snd (fun z => stablePermutation z.1) v = (c v).map stablePermutation := by
    unfold c condLaw
    rw [PMF.map_comp]
    rfl
  have hbits : Real.logb 2 ((2 ^ (2*n) : ℕ) : ℝ) = 2 * n := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul]
    norm_num
  have hcond : (∑' v, q v * entropyBits (c v)) ≤ residualEntropy K b + ENNReal.ofReal (2*(n : ℝ)) := by
    calc
      _ ≤ ∑' v, q v * ((entropyBits ((c v).map stablePermutation)) + ENNReal.ofReal (2*(n : ℝ))) := by
        apply ENNReal.tsum_le_tsum
        intro v
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← hbits]
        apply entropy_map_fiber_bound (c v) stablePermutation
        intro y
        convert stablePermutation_fiber_card (n := n) y using 1
        exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
      _ = _ := by
        simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, q.tsum_coe, one_mul]
        unfold residualEntropy
        rw [hj]
        dsimp only
        rw [show j.map Prod.snd = q from jointChannel_snd u f]
        congr 1
        apply tsum_congr
        intro v
        exact congrArg (fun law => q v * entropyBits law) (hcover v).symm
  have hγ : 0 ≤ gamma n ε δ := by
    unfold gamma
    apply add_nonneg
    · exact div_nonneg (by linarith [hprivacy.1]) (Real.log_nonneg (by norm_num))
    · exact div_nonneg (mul_nonneg hprivacy.2.1 (Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
  have hadd : 0 ≤ 2*(n : ℝ) + (n : ℝ) * gamma n ε δ := by positivity
  have H : ENNReal.ofReal ((n : ℝ)*Real.logb 2 n) ≤
      residualEntropy K b + ENNReal.ofReal (2*(n : ℝ) + (n : ℝ)*gamma n ε δ) := by
    refine hprior.trans ((add_le_add hcond info).trans (le_of_eq ?_))
    rw [add_assoc, ENNReal.ofReal_add (by positivity) (by positivity),
      show ENNReal.ofReal ((n : ℝ)*gamma n ε δ) = (n : ENNReal)*ENNReal.ofReal (gamma n ε δ) by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]]
  rw [show (n : ℝ) * (Real.logb 2 n - 2 - gamma n ε δ) =
    (n : ℝ)*Real.logb 2 n - (2*(n : ℝ) + (n : ℝ)*gamma n ε δ) by ring, ENNReal.ofReal_sub _ hadd]
  exact tsub_le_iff_right.mpr H

end DOPriorityQueue.Construction.Supplement
end ConditionalEntropyPacket

section ExactTarget
open scoped ENNReal
open DOPriorityQueue.Construction.Supplement

theorem solution (n T U w : ℕ) (K : TraceKernel w) (b : Fin n → ℕ)
    (ε δ : ℝ) (hn : 2 ≤ n) (hT : 2 * n ≤ T) (hU : n ≤ U)
    (_hb : Function.Injective b) (hprivacy : insertionDO K T U ε δ) :
    ENNReal.ofReal ((n : ℝ) * (Real.logb 2 n - 2 - gamma n ε δ)) ≤ residualEntropy K b :=
  residual_entropy_bound n T U w K b ε δ hn hT hU hprivacy
end ExactTarget
