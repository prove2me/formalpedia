-- Prove2me | solution 1 for ZLIPPadding.Padding.randomized_oracle_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:26:05.059489+00:00
-- url     : https://prove2.me/submissions/39e690ad-406a-4735-a857-565ccf2df93a

import Definitions.hex_04.hex_2b.Def_ZLIPPadding_Padding_Laws

open scoped ENNReal

namespace ZLIPPadding.Padding.F2

open Matrix

lemma qnorm_eq_dot {n : ℕ} (G : ZMat n) (a : ZVec n) : qnorm G a = a ⬝ᵥ G.mulVec a := rfl

lemma qnorm_factor {n : ℕ} (M : ZMat n) (a : ZVec n) :
    qnorm (M.transpose * M) a = ∑ i, (M.mulVec a i) ^ 2 := by
  rw [qnorm_eq_dot, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, sq]

lemma qnorm_stab {n : ℕ} (G V : ZMat n) (hV : Stabilizes G V) (a : ZVec n) :
    qnorm G (V.mulVec a) = qnorm G a := by
  rw [qnorm_eq_dot, qnorm_eq_dot]
  conv_rhs => rw [← hV.2]
  have : (V.transpose * G * V).mulVec a = V.transpose.mulVec (G.mulVec (V.mulVec a)) := by
    simp [Matrix.mulVec_mulVec, mul_assoc]
  rw [this, Matrix.dotProduct_mulVec a V.transpose, Matrix.vecMul_transpose]

lemma stab_mul {n : ℕ} {G V W : ZMat n} (hV : Stabilizes G V) (hW : Stabilizes G W) :
    Stabilizes G (V * W) := by
  obtain ⟨⟨V', h1, h2⟩, hV2⟩ := hV
  obtain ⟨⟨W', h3, h4⟩, hW2⟩ := hW
  refine ⟨⟨W' * V', ?_, ?_⟩, ?_⟩
  · rw [mul_assoc, ← mul_assoc W, h3, one_mul, h1]
  · rw [mul_assoc, ← mul_assoc V', h2, one_mul, h4]
  · rw [Matrix.transpose_mul, show W.transpose * V.transpose * G * (V * W)
        = W.transpose * (V.transpose * G * V) * W by simp only [mul_assoc], hV2, hW2]

lemma stab_inv {n : ℕ} {G V : ZMat n} (hV : Stabilizes G V) :
    ∃ W, Stabilizes G W ∧ W * V = 1 ∧ V * W = 1 := by
  obtain ⟨⟨W, h1, h2⟩, hV2⟩ := hV
  refine ⟨W, ⟨⟨V, h2, h1⟩, ?_⟩, h2, h1⟩
  calc W.transpose * G * W = W.transpose * (V.transpose * G * V) * W := by rw [hV2]
    _ = (V * W).transpose * G * (V * W) := by simp only [Matrix.transpose_mul, mul_assoc]
    _ = G := by rw [h1]; simp

/-- the set of integer vectors of fixed G-norm is finite -/
lemma finite_qnorm {n : ℕ} (G : ZMat n) (hG : ValidGram G) (c : ℤ) :
    {z : ZVec n | qnorm G z = c}.Finite := by
  obtain ⟨_, M, ⟨W, hMW, hWM⟩, rfl⟩ := hG
  have hbox : {w : ZVec n | ∑ i, w i ^ 2 = c}.Finite := by
    apply (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-c) c) (fun _ => Set.finite_Icc _ _)).subset
    intro w hw i
    simp only [Set.mem_setOf_eq] at hw
    have hle : w i ^ 2 ≤ c := by
      rw [← hw]
      exact Finset.single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h0 : |w i| ≤ w i ^ 2 := by
      rcases eq_or_ne (w i) 0 with h | h
      · simp [h]
      · have : 1 ≤ |w i| := Int.one_le_abs h
        nlinarith [sq_abs (w i)]
    have h1 : |w i| ≤ c := le_trans h0 hle
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    exact abs_le.mp h1
  have hinj : Function.Injective M.mulVec := by
    intro x y hxy
    have := congrArg W.mulVec hxy
    simpa [Matrix.mulVec_mulVec, hWM] using this
  apply (hbox.preimage hinj.injOn).subset
  intro z hz
  simp only [Set.mem_setOf_eq, Set.mem_preimage] at hz ⊢
  rw [← qnorm_factor]; exact hz

lemma orbit_finite {n : ℕ} (G : ZMat n) (hG : ValidGram G) (a : ZVec n) :
    (gramOrbit G a).Finite := by
  apply (finite_qnorm G hG (qnorm G a)).subset
  rintro z ⟨V, hV, rfl⟩
  exact qnorm_stab G V hV a

lemma map_inj_apply {α β : Type} (p : PMF α) (f : α → β) (hf : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb; rw [if_neg]; exact fun h => hb (hf h).symm

lemma iid_map {α β : Type} (κ : PMF α) (g : α → β) (t : ℕ) :
    (iid κ t).map (List.map g) = iid (κ.map g) t := by
  induction t with
  | zero => simp [iid, PMF.pure_map]
  | succ t ih =>
    simp only [iid]
    rw [PMF.map_bind, PMF.bind_map]
    congr 1; funext x
    rw [PMF.map_comp, Function.comp_def]
    simp only [List.map_cons]
    rw [← ih]
    simp only [Function.comp_apply, PMF.map_comp]
    rfl

end ZLIPPadding.Padding.F2

open ZLIPPadding.Padding ZLIPPadding.Padding.F2 in
theorem solution
    (n : ℕ) (G : ZMat n) (hG : ValidGram G)
    (μ : PMF (ZMat n × ZMat n)) (hμ : IdealRandomization G μ)
    (Good : ZVec n → Prop)
    (hGood : ∀ V, Stabilizes G V → ∀ z, Good z → Good (V.mulVec z))
    (A : ZMat n → PMF (ZVec n))
    (hA : ∀ H U, Unimodular U → H = U.transpose * G * U →
      ∀ q, A H q ≠ 0 → Good (U.mulVec q)) :
    let ν := mappedLaw μ A
    (∀ z, ν z ≠ 0 → Good z) ∧
    (∀ V, Stabilizes G V → ν.map V.mulVec = ν) ∧
    (∀ a, mass ν (gramOrbit G a) ≠ 0 →
      (gramOrbit G a).Finite ∧ ∀ z ∈ gramOrbit G a,
        ν z / mass ν (gramOrbit G a) = 1 / ((gramOrbit G a).ncard : ℝ≥0∞)) ∧
    (∀ a, (∀ z, Good z → z ∈ gramOrbit G a) →
      (∀ z, ν z ≠ 0 → z ∈ gramOrbit G a) ∧
      ∀ z ∈ gramOrbit G a, ν z = 1 / ((gramOrbit G a).ncard : ℝ≥0∞)) ∧
    (∀ t : ℕ, repeatedMapped μ A t = iid ν t) := by
  intro ν
  -- support
  have hsupp : ∀ z, ν z ≠ 0 → Good z := by
    intro z hz
    have hz' : z ∈ ν.support := hz
    simp only [ν, mappedLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz'
    obtain ⟨hu, hhu, q, hq, rfl⟩ := hz'
    obtain ⟨hU, hH⟩ := hμ.1 hu hhu
    exact hA hu.1 hu.2 hU hH q hq
  -- invariance
  have hinv : ∀ V, Stabilizes G V → ν.map V.mulVec = ν := by
    intro V hV
    simp only [ν, mappedLaw]
    rw [PMF.map_bind]
    conv_rhs => rw [← hμ.2 V hV, PMF.bind_map]
    congr 1; funext hu
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1; funext q
    simp [Function.comp_apply, Matrix.mulVec_mulVec]
  -- constant on orbits
  have hconst : ∀ V, Stabilizes G V → ∀ z, ν (V.mulVec z) = ν z := by
    intro V hV z
    obtain ⟨W, _, hWV, _⟩ := stab_inv hV
    have hinj : Function.Injective V.mulVec := by
      intro x y hxy
      have := congrArg W.mulVec hxy
      simpa [Matrix.mulVec_mulVec, hWV] using this
    rw [← map_inj_apply ν V.mulVec hinj z, hinv V hV]
  have horb_eq : ∀ a, ∀ z ∈ gramOrbit G a, ν z = ν a := by
    rintro a z ⟨V, hV, rfl⟩
    exact hconst V hV a
  have hmass : ∀ a, mass ν (gramOrbit G a) = ((gramOrbit G a).ncard : ℝ≥0∞) * ν a := by
    intro a
    have hfin := orbit_finite G hG a
    unfold mass
    rw [tsum_eq_sum (s := hfin.toFinset)]
    · rw [Finset.sum_congr rfl (g := fun _ => ν a), Finset.sum_const, nsmul_eq_mul,
        Set.ncard_eq_toFinset_card _ hfin]
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      rw [if_pos hx, horb_eq a x hx]
    · intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      rw [if_neg hx]
  have ha_mem : ∀ a, a ∈ gramOrbit G a := fun a =>
    ⟨1, ⟨⟨1, by simp, by simp⟩, by simp⟩, by simp⟩
  have hpart3 : ∀ a, mass ν (gramOrbit G a) ≠ 0 →
      (gramOrbit G a).Finite ∧ ∀ z ∈ gramOrbit G a,
        ν z / mass ν (gramOrbit G a) = 1 / ((gramOrbit G a).ncard : ℝ≥0∞) := by
    intro a hm
    refine ⟨orbit_finite G hG a, fun z hz => ?_⟩
    rw [hmass a, horb_eq a z hz]
    rw [hmass a] at hm
    have hc0 : ν a ≠ 0 := right_ne_zero_of_mul hm
    have hk0 : ((gramOrbit G a).ncard : ℝ≥0∞) ≠ 0 := left_ne_zero_of_mul hm
    have hctop : ν a ≠ ⊤ := PMF.apply_ne_top ν a
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hk0) (Or.inr hc0), one_div,
      mul_comm, ← mul_assoc, mul_comm (ν a), mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, mul_one]
  refine ⟨hsupp, hinv, hpart3, ?_, ?_⟩
  · intro a hall
    have hsub : ∀ z, ν z ≠ 0 → z ∈ gramOrbit G a := fun z hz => hall z (hsupp z hz)
    refine ⟨hsub, fun z hz => ?_⟩
    have hm1 : mass ν (gramOrbit G a) = 1 := by
      unfold mass
      rw [← PMF.tsum_coe ν]
      congr 1; funext x
      split_ifs with hx
      · rfl
      · by_contra hne; exact hx (hsub x (Ne.symm hne))
    have := (hpart3 a (by rw [hm1]; exact one_ne_zero)).2 z hz
    rwa [hm1, div_one] at this
  · intro t
    unfold repeatedMapped
    rw [iid_map]
    congr 1
    simp only [ν, mappedLaw, PMF.map_bind, PMF.map_comp]
    rfl
