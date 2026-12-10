-- Prove2me | solution 1 for SparseReznick.Psatz.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T10:17:34.437668+00:00
-- url     : https://prove2.me/submissions/ddf7cfb0-f926-420f-901a-977015789530

import Mathlib
import Definitions.hex_6d.hex_06.Def_SparseReznick_Psatz_Model
import Theorems.hex_22.hex_57.Thm_SparseReznick_Psatz_lemma_3_2
import Theorems.hex_82.hex_46.Thm_SparseReznick_Psatz_lemma_3_3
open MvPolynomial SparseReznick.Psatz

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

namespace SparseReznick.Psatz

lemma eval_sqNorm {n : ℕ} (x : Fin n → ℝ) :
    eval x (sqNorm Finset.univ) = ∑ i, x i ^ 2 := by simp [sqNorm]

lemma isCompact_sph (n : ℕ) : IsCompact {x : Fin n → ℝ | ∑ i, x i ^ 2 = 1} := by
  refine (isCompact_univ_pi fun _ : Fin n =>
    isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x hx i _ => ?_
  have : x i ^ 2 ≤ 1 := hx ▸ Finset.single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)
  constructor <;> nlinarith

def pj {n : ℕ} (J : Finset (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if i ∈ J then x i else 0

lemma continuous_pj {n : ℕ} (J : Finset (Fin n)) : Continuous (pj J) :=
  continuous_pi fun i => by unfold pj; split_ifs <;> fun_prop

lemma pj_pj {n : ℕ} (J : Finset (Fin n)) (x : Fin n → ℝ) : pj J (pj J x) = pj J x := by
  ext i; by_cases h : i ∈ J <;> simp [pj, h]

lemma pj_smul {n : ℕ} (J : Finset (Fin n)) (t : ℝ) (x : Fin n → ℝ) :
    pj J (t • x) = t • pj J x := by
  ext i; simp [pj]

lemma pj_neg {n : ℕ} (J : Finset (Fin n)) (x : Fin n → ℝ) : pj J (-x) = -pj J x := by
  ext i; by_cases h : i ∈ J <;> simp [pj, h]

lemma sum_pj_sq {n : ℕ} (J : Finset (Fin n)) (x : Fin n → ℝ) :
    ∑ i, pj J x i ^ 2 = ∑ i ∈ J, x i ^ 2 := by
  simp [pj, ite_pow, Finset.sum_ite_mem]

noncomputable def sub {n : ℕ} (J : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  aeval (fun i => if i ∈ J then X i else 0) p

lemma sub_mem {n : ℕ} (J : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    sub J p ∈ supported ℝ (↑J : Set (Fin n)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [sub] using (supported ℝ (↑J : Set (Fin n))).algebraMap_mem a
  | add p q hp hq => rw [sub, map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [sub, map_mul, aeval_X]; refine mul_mem hp ?_
    split_ifs with h
    · exact X_mem_supported.mpr h
    · exact zero_mem _

lemma eval_sub {n : ℕ} (J : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : eval x (sub J p) = eval (pj J x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [sub]
  | add p q hp hq => simp only [sub, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [sub, map_mul, aeval_X] at *; rw [hp]; by_cases h : i ∈ J <;> simp [pj, h]

lemma sub_hom {n m : ℕ} (J : Finset (Fin n)) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous m) : (sub J p).IsHomogeneous m := by
  have := hp.aeval (fun i => if i ∈ J then X i else 0) (n := 1) fun i => by
    split_ifs
    · exact isHomogeneous_X ℝ i
    · exact isHomogeneous_zero _ _ _
  rwa [one_mul] at this

lemma rf_eq {n : ℕ} (J : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    ratForm J (sub J p) k = fun x => ratForm Finset.univ p k (pj J x) := by
  funext x; simp [ratForm, eval_sub, sqNorm, sum_pj_sq]

lemma crf_of {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) {I J : Finset (Fin n)} (hJI : J ⊆ I)
    {f : (Fin n → ℝ) → ℝ} (hf : IsContRatForm I (2 * d) f) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous (2 * (d + k))) (hk : J.Nonempty ∨ k = 0) :
    IsContRatForm I (2 * d) (f + ratForm J (sub J p) k) := by
  have hr := lemma_3_2 hn d k hd p hp
  obtain ⟨hdep, hc, hh, P, Q, hP, hQ, hQ0, hPQ⟩ := hf
  have hS : sqNorm J ∈ supported ℝ (↑I : Set (Fin n)) :=
    Subalgebra.sum_mem _ fun i hi => pow_mem (X_mem_supported.mpr (hJI hi)) 2
  refine ⟨fun x y hxy => ?_, ?_, fun t x => ?_, P * sqNorm J ^ k + sub J p * Q,
    Q * sqNorm J ^ k, ?_, ?_, ?_, fun x hx => ?_⟩
  · have : pj J x = pj J y := by
      ext i; simp only [pj]; split_ifs with h; exacts [hxy i (hJI h), rfl]
    simp [rf_eq, this, hdep x y hxy]
  · rw [rf_eq]; exact hc.add (hr.1.comp (continuous_pj J))
  · simp only [Pi.add_apply, rf_eq, pj_smul, hr.2, hh]; ring
  · exact add_mem (mul_mem hP (pow_mem hS k))
      (mul_mem (supported_mono (Finset.coe_subset.mpr hJI) (sub_mem J p)) hQ)
  · exact mul_mem hQ (pow_mem hS k)
  · refine mul_ne_zero hQ0 ?_
    rcases hk with ⟨j, hj⟩ | rfl
    · refine pow_ne_zero _ fun h => ?_
      have := congrArg (eval fun _ => (1 : ℝ)) h
      simp [sqNorm] at this
      simp [this] at hj
    · simp
  · rw [map_mul] at hx
    have hQx := left_ne_zero_of_mul hx
    have hSx := right_ne_zero_of_mul hx
    simp only [Pi.add_apply, ratForm, hPQ x hQx, map_add, map_mul, map_pow] at *
    rw [div_add_div _ _ hQx hSx]; ring

lemma pd_of {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) {I J : Finset (Fin n)}
    {f : (Fin n → ℝ) → ℝ} (hh : ∀ (t : ℝ) x, f (t • x) = t ^ (2 * d) * f x)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous (2 * (d + k)))
    (h0 : ∀ v, (∃ i ∈ I, v i ≠ 0) → (∀ i ∈ J, v i = 0) → 0 < f v)
    (h1 : ∀ z, ∑ i ∈ J, z i ^ 2 = 1 → 0 < f z + eval (pj J z) p) :
    IsPDOn I (f + ratForm J (sub J p) k) := by
  have hr := lemma_3_2 hn d k hd p hp
  intro x hx
  rw [rf_eq, Pi.add_apply]
  rcases (Finset.sum_nonneg fun i (_ : i ∈ J) => sq_nonneg (x i)).eq_or_lt with hs | hs
  · have h0J : ∀ i ∈ J, x i = 0 := fun i hi =>
      pow_eq_zero_iff two_ne_zero |>.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).mp hs.symm i hi)
    have : pj J x = 0 := by ext i; simp only [pj]; split_ifs with h <;> simp [*]
    have e : ratForm Finset.univ p k 0 = 0 := by simpa [hd.ne'] using hr.2 0 0
    rw [this, e, add_zero]; exact h0 x hx h0J
  · set r := √(∑ i ∈ J, x i ^ 2)
    have hr0 : 0 < r := Real.sqrt_pos.mpr hs
    have hz : ∑ i ∈ J, (r⁻¹ • x) i ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
        Real.sq_sqrt hs.le, r]
      exact inv_mul_cancel₀ hs.ne'
    have hx' : x = r • (r⁻¹ • x) := (smul_inv_smul₀ hr0.ne' x).symm
    have e1 : ratForm Finset.univ p k (pj J (r⁻¹ • x)) = eval (pj J (r⁻¹ • x)) p := by
      rw [ratForm, eval_sqNorm, sum_pj_sq, hz, one_pow, div_one]
    have := h1 _ hz
    rw [hx', pj_smul, hr.2, hh, e1, ← mul_add]
    positivity

lemma side {n d : ℕ} (hd : 0 < d) {I I' : Finset (Fin n)} {f g : (Fin n → ℝ) → ℝ}
    (hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < f x + g x) (hdf : DependsOn I f)
    (hdg : DependsOn I' g) (hg : ∀ (t : ℝ) x, g (t • x) = t ^ (2 * d) * g x) (v : Fin n → ℝ)
    (h1 : ∃ i ∈ I, v i ≠ 0) (h2 : ∀ i ∈ I, i ∈ I' → v i = 0) : 0 < f v := by
  obtain ⟨j, hj, hvj⟩ := h1
  have e1 : f (pj I v) = f v := hdf _ _ fun i hi => by simp [pj, hi]
  have e2 : g (pj I v) = g 0 := hdg _ _ fun i hi => by
    simp only [pj, Pi.zero_apply]; split_ifs with h; exacts [h2 i h hi, rfl]
  have e3 : g 0 = 0 := by simpa [hd.ne'] using hg 0 0
  simpa [e1, e2, e3] using hpos (pj I v) fun h =>
    hvj (by simpa [pj, hj] using congrFun h j)

lemma key {n d : ℕ} (hd : 0 < d) {I J : Finset (Fin n)} {f : (Fin n → ℝ) → ℝ}
    (hdep : DependsOn I f) (hc : Continuous f) (hh : ∀ (t : ℝ) x, f (t • x) = t ^ (2 * d) * f x)
    (hp : ∀ v, (∃ i ∈ I, v i ≠ 0) → (∀ i ∈ J, v i = 0) → 0 < f v) :
    ∃ m : (Fin n → ℝ) → ℝ, Continuous m ∧
      (∀ w, ∑ i ∈ J, w i ^ 2 = 1 → m w ≤ f w) ∧
      (∀ z, ∃ y, pj (I \ J) y = y ∧ m z = f (pj J z + y)) ∧
      ∀ z, m (pj J z) = m z := by
  have hsplit : ∀ w, f (pj J w + pj (I \ J) w) = f w := fun w => hdep _ _ fun i hi => by
    by_cases h : i ∈ J <;> simp [pj, h, hi]
  -- coercivity: far from `J`, `f` dominates its values on the `J`-part
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin n → ℝ) 1).exists_bound_of_continuousOn
    hc.continuousOn
  let K1 := Metric.sphere (0 : Fin n → ℝ) 1 ∩ {u | pj (I \ J) u = u}
  have hK : IsCompact (K1 ×ˢ Metric.closedBall (0 : Fin n → ℝ) 1) :=
    ((isCompact_sphere 0 1).inter_right (isClosed_eq (continuous_pj _) continuous_id)).prod
      (isCompact_closedBall 0 1)
  have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ q ∈ K1 ×ˢ Metric.closedBall (0 : Fin n → ℝ) 1,
      0 < f (q.1 + t • q.2) - B * t ^ (2 * d) := by
    refine hK.eventually_forall_of_forall_eventually fun q hq => ?_
    have hcont : Continuous fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) =>
        f (z.2.1 + z.1 • z.2.2) - B * z.1 ^ (2 * d) := by fun_prop
    refine hcont.continuousAt.eventually (lt_mem_nhds ?_)
    obtain ⟨⟨hu1, hu2⟩, -⟩ := hq
    have hu0 : q.1 ≠ 0 := fun h => by simp [h] at hu1
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu0
    have hu : ∀ i, q.1 i = if i ∈ I \ J then q.1 i else 0 := fun i => congrFun hu2.symm i
    have hiIJ : i ∈ I \ J := by by_contra h; exact hi (by rw [hu i, if_neg h]; rfl)
    simpa [hd.ne'] using hp q.1 ⟨i, (Finset.mem_sdiff.mp hiIJ).1, hi⟩ fun j hj => by
      rw [hu j, if_neg fun h => (Finset.mem_sdiff.mp h).2 hj]
  obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff.mp hev
  set R := 2 / ε
  have hR : 0 ≤ R := by positivity
  have hco : ∀ w, ∑ i ∈ J, w i ^ 2 = 1 → R < ‖pj (I \ J) w‖ → f (pj J w) ≤ f w := by
    intro w hw hRw
    set r := ‖pj (I \ J) w‖
    have hr0 : 0 < r := hR.trans_lt hRw
    have hJw : pj J w ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := by
      refine mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_)
      simp only [pj]
      split_ifs with h
      · have : w i ^ 2 ≤ 1 := by
          rw [← hw]; exact Finset.single_le_sum (f := fun i => w i ^ 2) (fun j _ => sq_nonneg _) h
        rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith
      · simp
    have hK1 : r⁻¹ • pj (I \ J) w ∈ K1 := by
      refine ⟨?_, by simp [pj_smul, pj_pj]⟩
      simp [norm_smul, r, hr0.ne']
    have ht : dist r⁻¹ 0 < ε := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0)]
      calc r⁻¹ < R⁻¹ := inv_strictAnti₀ (by positivity) hRw
        _ < ε := by rw [inv_div]; linarith
    have h1 := hεt ht (r⁻¹ • pj (I \ J) w, pj J w) (Set.mk_mem_prod hK1 hJw)
    have h2 : f w = r ^ (2 * d) * f (r⁻¹ • pj (I \ J) w + r⁻¹ • pj J w) := by
      rw [← hh, smul_add, smul_inv_smul₀ hr0.ne', smul_inv_smul₀ hr0.ne', add_comm, hsplit]
    have h3 : r ^ (2 * d) * (B * r⁻¹ ^ (2 * d)) = B := by
      rw [inv_pow, mul_comm B, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have h4 := (le_abs_self _).trans (hB _ hJw)
    simp only at h1
    nlinarith [pow_pos hr0 (2 * d)]
  have hg : Continuous fun q : (Fin n → ℝ) × (Fin n → ℝ) => f (pj J q.1 + pj (I \ J) q.2) :=
    hc.comp (((continuous_pj J).comp continuous_fst).add ((continuous_pj _).comp continuous_snd))
  have hbdd : ∀ z, BddBelow ((fun y => f (pj J z + pj (I \ J) y)) '' Metric.closedBall 0 R) :=
    fun z => (isCompact_closedBall 0 R).bddBelow_image
      (hg.comp (Continuous.prodMk_right z)).continuousOn
  refine ⟨fun z => sInf ((fun y => f (pj J z + pj (I \ J) y)) '' Metric.closedBall 0 R),
    (isCompact_closedBall 0 R).continuous_sInf hg, fun w hw => ?_, fun z => ?_,
    fun z => by simp only [pj_pj]⟩
  · by_cases h : ‖pj (I \ J) w‖ ≤ R
    · refine csInf_le (hbdd w) ⟨pj (I \ J) w, mem_closedBall_zero_iff.mpr h, ?_⟩
      simp only [pj_pj, hsplit]
    · refine (csInf_le (hbdd w) ⟨0, Metric.mem_closedBall_self hR, rfl⟩).trans ?_
      have : pj (I \ J) (0 : Fin n → ℝ) = 0 := by ext i; simp [pj]
      simpa [this] using hco w hw (not_le.mp h)
  · obtain ⟨y, -, hy⟩ :=
      ((isCompact_closedBall 0 R).image (hg.comp (Continuous.prodMk_right z))).sInf_mem
      ((Metric.nonempty_closedBall.mpr hR).image _)
    exact ⟨pj (I \ J) y, pj_pj _ _, hy.symm⟩

lemma even_of {n d : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hh : ∀ (t : ℝ) x, f (t • x) = t ^ (2 * d) * f x) (x : Fin n → ℝ) : f (-x) = f x := by
  simpa [pow_mul] using hh (-1) x

lemma core {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {I1 I2 : Finset (Fin n)}
    {f1 f2 : (Fin n → ℝ) → ℝ} (hf1 : IsContRatForm I1 (2 * d) f1)
    (hf2 : IsContRatForm I2 (2 * d) f2)
    (hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < f1 x + f2 x)
    (s1 : ∀ v, (∃ i ∈ I1, v i ≠ 0) → (∀ i ∈ I1 ∩ I2, v i = 0) → 0 < f1 v)
    (s2 : ∀ v, (∃ i ∈ I2, v i ≠ 0) → (∀ i ∈ I1 ∩ I2, v i = 0) → 0 < f2 v) :
    ∃ (k : ℕ) (p : MvPolynomial (Fin n) ℝ), p.IsHomogeneous (2 * (d + k)) ∧
      ∀ z, ∑ i ∈ I1 ∩ I2, z i ^ 2 = 1 →
        eval (pj (I1 ∩ I2) z) p < f1 z ∧ -f2 z < eval (pj (I1 ∩ I2) z) p := by
  set J := I1 ∩ I2
  obtain ⟨m1, c1, a1, b1, p1⟩ := key (I := I1) (J := J) hd hf1.1 hf1.2.1 hf1.2.2.1 s1
  obtain ⟨m2, c2, a2, b2, p2⟩ := key (I := I2) (J := J) hd hf2.1 hf2.2.1 hf2.2.2.1 s2
  have hsum : ∀ z, pj J z ≠ 0 → 0 < m1 z + m2 z := by
    intro z hz
    obtain ⟨y1, hy1, e1⟩ := b1 z
    obtain ⟨y2, hy2, e2⟩ := b2 z
    have z1 : ∀ i, (i ∈ J ∨ i ∉ I1) → y1 i = 0 := fun i hi => by
      rw [← hy1]; simp only [pj, Finset.mem_sdiff]; rw [if_neg (by tauto)]
    have z2 : ∀ i, (i ∈ J ∨ i ∉ I2) → y2 i = 0 := fun i hi => by
      rw [← hy2]; simp only [pj, Finset.mem_sdiff]; rw [if_neg (by tauto)]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    have hiJ : i ∈ J := by by_contra h; exact hi (by simp [pj, h])
    have hv : (pj J z + y1 + y2) i ≠ 0 := by
      rw [Pi.add_apply, Pi.add_apply, z1 i (Or.inl hiJ), z2 i (Or.inl hiJ), add_zero, add_zero]
      exact hi
    have g1 : f1 (pj J z + y1 + y2) = f1 (pj J z + y1) := hf1.1 _ _ fun i hi => by
      have : i ∈ J ∨ i ∉ I2 := by by_cases h : i ∈ I2 <;> simp [J, h, hi]
      simp [z2 i this]
    have g2 : f2 (pj J z + y1 + y2) = f2 (pj J z + y2) := hf2.1 _ _ fun i hi => by
      have : i ∈ J ∨ i ∉ I1 := by by_cases h : i ∈ I1 <;> simp [J, h, hi]
      simp [z1 i this]
    have := hpos (pj J z + y1 + y2) fun h => hv (congrFun h i)
    rw [g1, g2, ← e1, ← e2] at this
    exact this
  set S' := {x : Fin n → ℝ | ∑ i, x i ^ 2 = 1} ∩ {x | pj J x = x}
  have hS' : IsCompact S' :=
    (isCompact_sph n).inter_right (isClosed_eq (continuous_pj J) continuous_id)
  obtain ⟨δ, hδ, hδz⟩ := hS'.exists_forall_le' (a := 0)
    (f := fun z => m1 z + m1 (-z) + m2 z + m2 (-z)) (by fun_prop : Continuous _).continuousOn
    fun z hz => by
      have hz0 : pj J z ≠ 0 := fun h => by
        have := hz.1; rw [← hz.2, h] at this; simp at this
      have := hsum z hz0
      have := hsum (-z) (by rw [pj_neg]; exact neg_ne_zero.mpr hz0)
      linarith
  set H : (Fin n → ℝ) → ℝ := fun z => (m1 z + m1 (-z) - m2 z - m2 (-z)) / 4
  obtain ⟨q, hq, hu⟩ := lemma_3_3 hn H (fun x => by simp only [H, neg_neg]; ring)
    (by fun_prop : Continuous H).continuousOn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hu (δ / 4) (by positivity))
  refine ⟨N, q (d + N), (hq (d + N)).1, fun z hz => ?_⟩
  have hw : pj J z ∈ {x : Fin n → ℝ | ∑ i, x i ^ 2 = 1} := by
    show ∑ i, pj J z i ^ 2 = 1; rw [sum_pj_sq, hz]
  have h1 := hN (d + N) (by omega) _ hw
  rw [Real.dist_eq, abs_lt] at h1
  have h2 := hδz _ ⟨hw, pj_pj J z⟩
  have hz' : ∑ i ∈ J, (-z) i ^ 2 = 1 := by simpa using hz
  have e1 := p1 (-z)
  have e2 := p2 (-z)
  rw [pj_neg] at e1 e2
  simp only [H, p1, p2, e1, e2] at h1 h2
  have := a1 z hz
  have := a1 (-z) hz'
  have := a2 z hz
  have := a2 (-z) hz'
  rw [even_of hf1.2.2.1] at *
  rw [even_of hf2.2.2.1] at *
  constructor <;> linarith

end SparseReznick.Psatz

theorem solution {n : ℕ} (hn : 0 < n) (I1 I2 : Finset (Fin n))
    (_hcover : I1 ∪ I2 = Finset.univ) (d : ℕ) (hd : 0 < d)
    (f1 f2 : (Fin n → ℝ) → ℝ)
    (hf1 : IsContRatForm I1 (2 * d) f1)
    (hf2 : IsContRatForm I2 (2 * d) f2)
    (hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < f1 x + f2 x) :
    ∃ (k : ℕ) (q : MvPolynomial (Fin n) ℝ),
      q ∈ MvPolynomial.supported ℝ (↑(I1 ∩ I2) : Set (Fin n)) ∧
      q.IsHomogeneous (2 * (d + k)) ∧
      let phi := ratForm (I1 ∩ I2) q k
      IsContRatForm I1 (2 * d) (f1 - phi) ∧
      IsPDOn I1 (f1 - phi) ∧
      IsContRatForm I2 (2 * d) (f2 + phi) ∧
      IsPDOn I2 (f2 + phi) := by
  set J := I1 ∩ I2
  have s1 : ∀ v, (∃ i ∈ I1, v i ≠ 0) → (∀ i ∈ J, v i = 0) → 0 < f1 v := fun v h1 h2 =>
    side hd hpos hf1.1 hf2.1 hf2.2.2.1 v h1 fun i hi hi' => h2 i (Finset.mem_inter.mpr ⟨hi, hi'⟩)
  have s2 : ∀ v, (∃ i ∈ I2, v i ≠ 0) → (∀ i ∈ J, v i = 0) → 0 < f2 v := fun v h1 h2 =>
    side hd (fun x hx => add_comm (f1 x) _ ▸ hpos x hx) hf2.1 hf1.1 hf1.2.2.1 v h1
      fun i hi hi' => h2 i (Finset.mem_inter.mpr ⟨hi', hi⟩)
  -- `k = 0` when `J = ∅`: otherwise the denominator `sqNorm J ^ k` is the zero polynomial
  obtain ⟨k, p, hp, hk, hpz⟩ : ∃ (k : ℕ) (p : MvPolynomial (Fin n) ℝ),
      p.IsHomogeneous (2 * (d + k)) ∧ (J.Nonempty ∨ k = 0) ∧ ∀ z, ∑ i ∈ J, z i ^ 2 = 1 →
        eval (pj J z) p < f1 z ∧ -f2 z < eval (pj J z) p := by
    by_cases hJ : J.Nonempty
    · obtain ⟨k, p, h1, h2⟩ := core hn hd hf1 hf2 hpos s1 s2
      exact ⟨k, p, h1, Or.inl hJ, h2⟩
    · refine ⟨0, 0, isHomogeneous_zero _ _ _, Or.inr rfl, fun z hz => ?_⟩
      simp [Finset.not_nonempty_iff_eq_empty.mp hJ] at hz
  have hneg : f1 - ratForm J (sub J p) k = f1 + ratForm J (sub J (-p)) k := by
    funext x; simp [ratForm, sub, neg_div, sub_eq_add_neg]
  have h : IsContRatForm I1 (2 * d) (f1 - ratForm J (sub J p) k) ∧
      IsPDOn I1 (f1 - ratForm J (sub J p) k) ∧
      IsContRatForm I2 (2 * d) (f2 + ratForm J (sub J p) k) ∧
      IsPDOn I2 (f2 + ratForm J (sub J p) k) := by
    rw [hneg]
    refine ⟨crf_of hn hd Finset.inter_subset_left hf1 hp.neg hk,
      pd_of hn hd hf1.2.2.1 hp.neg s1 fun z hz => ?_,
      crf_of hn hd Finset.inter_subset_right hf2 hp hk,
      pd_of hn hd hf2.2.2.1 hp s2 fun z hz => ?_⟩
    · rw [map_neg]; linarith [(hpz z hz).1]
    · linarith [(hpz z hz).2]
  exact ⟨k, sub J p, sub_mem J p, sub_hom J hp, h⟩
