-- Prove2me | solution 1 for OracleDistill.theorem_2b
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:59:55.190861+00:00
-- url     : https://prove2.me/submissions/0db6488e-8ff7-4088-bdae-2982351c349f

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Theorems.hex_9d.hex_0d.Thm_OracleDistill_lemma_35
import Theorems.hex_24.hex_54.Thm_OracleDistill_lemma_37
import Theorems.hex_3e.hex_17.Thm_OracleDistill_lemma_38
import Theorems.hex_a4.hex_b2.Thm_OracleDistill_lemma_39

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L40

lemma sgn_sq {k : ℕ} (a z : Bits k) : star (sgn a z) * sgn a z = 1 := by
  unfold sgn
  rw [star_pow, star_neg, star_one, ← mul_pow]
  norm_num

lemma oracle_unitary {n m : ℕ} (f : Bits n → Bits m) : (boolOracleU f)ᴴ * boolOracleU f = 1 := by
  unfold boolOracleU
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext xy
  exact sgn_sq _ _

lemma uAt_unitary {S : Type} [Fintype S] [DecidableEq S] {T : ℕ}
    (U : Fin (T + 1) → Matrix.unitaryGroup S ℂ) (t : ℕ) : (uAt U t)ᴴ * uAt U t = 1 := by
  unfold uAt
  split_ifs with h
  · exact Matrix.UnitaryGroup.star_mul_self (U ⟨t, h⟩)
  · simp

lemma iso_isometry {O A : Type} [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A] {T : ℕ}
    (Q : PureODProtocol O A T) (G : Matrix O O ℂ) (hG : Gᴴ * G = 1) :
    ∀ t, (Q.isoAfter G t)ᴴ * Q.isoAfter G t = 1 := by
  intro t
  induction t with
  | zero =>
    simp only [PureODProtocol.isoAfter]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (uAt Q.U 0)ᴴ,
      uAt_unitary, Matrix.one_mul]
    ext o o'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have hu := Q.anc_unit
    unfold IsUnitVec at hu
    by_cases h : o = o'
    · subst h
      simp only [if_true]
      rw [Finset.sum_eq_single o]
      · simp only [if_true]
        have : ∀ a, star (Q.anc a) * Q.anc a = ((‖Q.anc a‖ ^ 2 : ℝ) : ℂ) := by
          intro a; rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
        simp_rw [this]
        rw [← Complex.ofReal_sum, hu, Complex.ofReal_one]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ o) h
    · simp only [h, if_false]
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro a _
      by_cases hb : b = o
      · subst hb; simp [h]
      · simp [hb]
  | succ t ih =>
    simp only [PureODProtocol.isoAfter]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    have hGK : (G ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (G ⊗ₖ (1 : Matrix A A ℂ)) = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hG, Matrix.one_mul, Matrix.one_kronecker_one]
    calc (Q.isoAfter G t)ᴴ * ((G ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (uAt Q.U (t + 1))ᴴ) *
          (uAt Q.U (t + 1) * (G ⊗ₖ (1 : Matrix A A ℂ)) * Q.isoAfter G t)
        = (Q.isoAfter G t)ᴴ * ((G ⊗ₖ (1 : Matrix A A ℂ))ᴴ * ((uAt Q.U (t + 1))ᴴ *
            uAt Q.U (t + 1)) * (G ⊗ₖ (1 : Matrix A A ℂ))) * Q.isoAfter G t := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [uAt_unitary, Matrix.mul_one, hGK, Matrix.mul_one, ih]

lemma ip_eq {S : Type} [Fintype S] (v w : S → ℂ) : ip v w = star v ⬝ᵥ w := by
  unfold ip; simp [dotProduct]

lemma ip_mulVec {S S' : Type} [Fintype S] [Fintype S'] (M : Matrix S' S ℂ) (v w : S → ℂ) :
    ip (M *ᵥ v) (M *ᵥ w) = ip v ((Mᴴ * M) *ᵥ w) := by
  rw [ip_eq, ip_eq, Matrix.star_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec (star v) Mᴴ]

lemma unit_of_iso {S S' : Type} [Fintype S] [Fintype S'] [DecidableEq S] (M : Matrix S' S ℂ)
    (hM : Mᴴ * M = 1)
    (v : S → ℂ) (hv : IsUnitVec v) : IsUnitVec (M *ᵥ v) := by
  have h1 : ∀ (u : S' → ℂ), ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) = ip u u := by
    intro u
    unfold ip
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  have h2 : ∀ (u : S → ℂ), ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) = ip u u := by
    intro u
    unfold ip
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  unfold IsUnitVec at hv ⊢
  have := h1 (M *ᵥ v)
  rw [ip_mulVec, hM, Matrix.one_mulVec, ← h2, hv] at this
  exact_mod_cast this

lemma unit_reindex {S S' : Type} [Fintype S] [Fintype S'] (e : S ≃ S') (v : S → ℂ)
    (hv : IsUnitVec v) : IsUnitVec (v ∘ e.symm) := by
  unfold IsUnitVec at hv ⊢
  rw [← hv]
  exact Equiv.sum_comp e.symm (fun i => ‖v i‖ ^ 2)

lemma ip_reindex {S S' : Type} [Fintype S] [Fintype S'] (e : S ≃ S') (v w : S → ℂ) :
    ip (v ∘ e.symm) (w ∘ e.symm) = ip v w := by
  unfold ip
  exact Equiv.sum_comp e.symm (fun i => star (v i) * w i)

lemma unit_pairInput {n m : ℕ} (x0 : Bits n) : IsUnitVec (pairInput (m := m) x0) := by
  unfold IsUnitVec pairInput
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x0]
  · simp only [ket, if_true, one_mul]
    simp only [plusState, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow, ← pow_mul]
    rw [Finset.sum_const, Finset.card_univ]
    have : Fintype.card (Bits m) = 2 ^ m := by simp
    rw [this, nsmul_eq_mul]
    have h2 : Real.sqrt 2 ^ (m * 2) = 2 ^ m := by
      rw [pow_mul', Real.sq_sqrt (by norm_num)]
    rw [h2]
    push_cast
    field_simp
  · intro b _ hb
    simp [ket, hb]
  · intro h; exact absurd (Finset.mem_univ x0) h

lemma ip_mulVec2 {S S' : Type} [Fintype S] [Fintype S'] (M₁ M₂ : Matrix S' S ℂ) (v w : S → ℂ) :
    ip (M₁ *ᵥ v) (M₂ *ᵥ w) = ip v ((M₁ᴴ * M₂) *ᵥ w) := by
  rw [ip_eq, ip_eq, Matrix.star_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec (star v) M₁ᴴ]

lemma reindex_mulVec {S S' : Type} [Fintype S] [Fintype S'] [DecidableEq S] [DecidableEq S']
    (e : S ≃ S') (M : Matrix S S ℂ) (w : S → ℂ) :
    reindex e e M *ᵥ (w ∘ e.symm) = (M *ᵥ w) ∘ e.symm := by
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

lemma proj_iso {S S' : Type} [Fintype S] [Fintype S'] [DecidableEq S] [DecidableEq S']
    (V : Matrix S' S ℂ) (hV : Vᴴ * V = 1) : IsProj (V * Vᴴ) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]

lemma proj_reindex {S S' : Type} [Fintype S] [Fintype S'] [DecidableEq S] [DecidableEq S']
    (e : S ≃ S') (P : Matrix S S ℂ) (hP : IsProj P) : IsProj (reindex e e P) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_reindex, hP.1]
  · rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hP.2]

/-- Positivity of the Christoffel function of a codespace containing a unit vector. -/
lemma christoffel_nonneg {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (r : ℕ)
    (P : Matrix (Bits n × E) (Bits n × E) ℂ) (hP : IsProj P) (C : Matrix (Kr n r) (Kr n r) ℂ)
    (hK : KLC r P C) (ψ : Bits n × E → ℂ) (hψ : IsUnitVec ψ) (hψP : P *ᵥ ψ = ψ) (z : Bits n) :
    0 ≤ christoffel C z := by
  have hC35 := (lemma_35 r P hP C hK ψ hψ hψP).2
  have hpsd : ∀ u : Kr n r → ℝ, 0 ≤ (∑ a, ∑ b, (u a : ℂ) * C a b * (u b : ℂ)).re := by
    intro u
    have h := hC35.dotProduct_mulVec_nonneg (fun a => (u a : ℂ))
    have e : star (fun a => (u a : ℂ)) ⬝ᵥ (C *ᵥ fun a => (u a : ℂ)) =
        ∑ a, ∑ b, (u a : ℂ) * C a b * (u b : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [e] at h
    exact (Complex.nonneg_iff.mp h).1
  have h0r : weight (fun _ : Fin n => false) ≤ r := by simp [weight]
  set a0 : Kr n r := ⟨fun _ => false, h0r⟩
  unfold christoffel
  apply le_csInf
  · refine ⟨_, fun a => if a = a0 then 1 else 0, ?_, rfl⟩
    rw [Finset.sum_eq_single a0]
    · simp [vchar, a0, dotB]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ a0) h
  · rintro t ⟨u, -, rfl⟩
    exact hpsd u

lemma grover_ne {n : ℕ} (x y z : Bits n) (hxy : x ≠ y) :
    groverFun x z ≠ groverFun y z ↔ (z = x ∨ z = y) := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    apply h
    funext i
    simp [groverFun, hc.1, hc.2]
  · rintro (rfl | rfl)
    · intro h
      have := congrFun h 0
      simp [groverFun, hxy] at this
    · intro h
      have := congrFun h 0
      simp [groverFun, Ne.symm hxy] at this

end L40

namespace T2B

open L40

lemma gpair_bound {n m T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (Q : PureODProtocol (Bits n × Bits m) A T) (r : ℕ) (F0 : Set (Bits n → Bits m))
    (C : ℕ → Matrix (Kr n r) (Kr n r) ℂ)
    (hKLC : ∀ t < T, ∀ f ∈ F0, KLC r (Q.preProj f t) (C t))
    (t : ℕ) (ht : t < T) (f g : Bits n → Bits m) (hf : f ∈ F0) (hg : g ∈ F0) (x0 : Bits n) :
    |(ip (Q.stateAfter (boolOracleU f) (pairInput x0) (t + 1))
        (Q.stateAfter (boolOracleU g) (pairInput x0) (t + 1))).re -
      (ip (Q.stateAfter (boolOracleU f) (pairInput x0) t)
        (Q.stateAfter (boolOracleU g) (pairInput x0) t)).re| ≤
      2 * ∑ z : Bits n, if f z ≠ g z then christoffel (C t) z else 0 := by
  have hsucc : ∀ G : Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ,
      Q.stateAfter G (pairInput x0) (t + 1) =
        (uAt Q.U (t + 1) * (G ⊗ₖ (1 : Matrix A A ℂ))) *ᵥ Q.stateAfter G (pairInput x0) t := by
    intro G
    simp only [PureODProtocol.stateAfter, PureODProtocol.isoAfter]
    rw [Matrix.mulVec_mulVec]
  rw [hsucc, hsucc, ip_mulVec2]
  have hM : (uAt Q.U (t + 1) * (boolOracleU f ⊗ₖ (1 : Matrix A A ℂ)))ᴴ *
      (uAt Q.U (t + 1) * (boolOracleU g ⊗ₖ (1 : Matrix A A ℂ))) =
      ((boolOracleU f)ᴴ * boolOracleU g) ⊗ₖ (1 : Matrix A A ℂ) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (uAt Q.U (t + 1))ᴴ,
      uAt_unitary, Matrix.one_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hM]
  set e := regroup n m A with he
  set vx := Q.stateAfter (boolOracleU f) (pairInput x0) t with hvx
  set vy := Q.stateAfter (boolOracleU g) (pairInput x0) t with hvy
  have h1 : ip vx vy = ip (vx ∘ e.symm) (vy ∘ e.symm) := (ip_reindex e vx vy).symm
  have h2 : ip vx ((((boolOracleU f)ᴴ * boolOracleU g) ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ vy) =
      ip (vx ∘ e.symm) (reindex e e (((boolOracleU f)ᴴ * boolOracleU g) ⊗ₖ
        (1 : Matrix A A ℂ)) *ᵥ (vy ∘ e.symm)) := by
    rw [reindex_mulVec, ip_reindex]
  have hiso : ∀ h : Bits n → Bits m,
      (Q.isoAfter (boolOracleU h) t)ᴴ * Q.isoAfter (boolOracleU h) t = 1 :=
    fun h => iso_isometry Q _ (oracle_unitary h) t
  have hP : ∀ h : Bits n → Bits m, IsProj (Q.preProj h t) := fun h =>
    proj_reindex _ _ (proj_iso _ (hiso h))
  have hunit : ∀ h : Bits n → Bits m,
      IsUnitVec (Q.stateAfter (boolOracleU h) (pairInput x0) t ∘ e.symm) := fun h =>
    unit_reindex e _ (unit_of_iso _ (hiso h) _ (unit_pairInput x0))
  have hrange : ∀ h : Bits n → Bits m,
      Q.preProj h t *ᵥ (Q.stateAfter (boolOracleU h) (pairInput x0) t ∘ e.symm) =
        Q.stateAfter (boolOracleU h) (pairInput x0) t ∘ e.symm := by
    intro h
    unfold PureODProtocol.preProj PureODProtocol.preQueryProj
    rw [← he, reindex_mulVec]
    congr 1
    unfold PureODProtocol.stateAfter
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hiso, Matrix.mul_one]
  have h39 := lemma_39 r (Q.preProj f t) (Q.preProj g t) (hP _) (hP _)
    (C t) (C t) (hKLC t ht f hf) (hKLC t ht g hg) _ _ (hunit _) (hunit _)
    (hrange _) (hrange _) f g
  rw [← he, ← hvx, ← hvy, ← h1, ← h2] at h39
  have hsum : (∑ z : Bits n, if f z ≠ g z then
      Real.sqrt (christoffel (C t) z * christoffel (C t) z) else 0) =
      ∑ z : Bits n, if f z ≠ g z then christoffel (C t) z else 0 := by
    apply Finset.sum_congr rfl; intro z _
    split_ifs
    · exact Real.sqrt_mul_self (christoffel_nonneg r (Q.preProj f t) (hP f) (C t)
        (hKLC t ht f hf) _ (hunit f) (hrange f) z)
    · rfl
  rw [hsum] at h39
  calc |(ip vx ((((boolOracleU f)ᴴ * boolOracleU g) ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ vy)).re -
        (ip vx vy).re|
      = |(ip vx vy - ip vx ((((boolOracleU f)ᴴ * boolOracleU g) ⊗ₖ
          (1 : Matrix A A ℂ)) *ᵥ vy)).re| := by
        rw [Complex.sub_re, abs_sub_comm]
    _ ≤ ‖ip vx vy - ip vx ((((boolOracleU f)ᴴ * boolOracleU g) ⊗ₖ
          (1 : Matrix A A ℂ)) *ᵥ vy)‖ := Complex.abs_re_le_norm _
    _ ≤ _ := h39

end T2B

/-- **Theorem 2b** (Query complexity lower bound for distilling arbitrary families of Boolean oracles;
arXiv:2609.31596v1, Theorem 2b, p. 17). Any OD protocol that distills `O_{F₀}` with `|F₀| ≥ 2` into
itself with precision `ϵ ≤ 1/2`, and whose pre-query subspaces satisfy the KLC (38) for all `Z` errors
of weight at most `r` with a label-independent KL matrix `C_t` for each query round `t`, has query
complexity `T_OD = Ω(M_r/(N max_z l_z))` (41) for every choice of the weights `μ`, with `l_z` of
Eq. (40).
Encoding: one universal constant `c > 0` before `n, m, r, F₀, μ, ϵ` and the protocol (purified
ancilla). -/
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m r : ℕ) (F0 : Set (Bits n → Bits m)), (∃ f ∈ F0, ∃ g ∈ F0, f ≠ g) →
      ∀ (μ : (Bits n → Bits m) × (Bits n → Bits m) → ℝ), IsPairWeights F0 μ →
      ∀ (ϵ : ℝ), ϵ ≤ 1 / 2 →
      ∀ {A : Type} [Fintype A] [DecidableEq A] (T : ℕ) (Q : PureODProtocol (Bits n × Bits m) A T),
        Q.Distills (fun f => boolOracle f) (fun f => boolOracle f) F0 ϵ →
        (∃ C : ℕ → Matrix (Kr n r) (Kr n r) ℂ, ∀ t < T, ∀ f ∈ F0, KLC r (Q.preProj f t) (C t)) →
        c * ((Mr n r : ℝ) / ((2 : ℝ) ^ n * ⨆ z : Bits n, lz μ z)) ≤ T := by
  refine ⟨1 / 16, by norm_num, ?_⟩
  intro n m r F0 hF0 μ hμ ϵ hϵ A _ _ T Q hD hC
  obtain ⟨C, hC⟩ := hC
  obtain ⟨hμ0, hμsupp, hμ1⟩ := hμ
  obtain ⟨f₀, hf₀, -⟩ := hF0
  set L := ⨆ z : Bits n, lz μ z with hLdef
  set N : ℝ := (2 : ℝ) ^ n with hNdef
  set M : ℝ := (Mr n r : ℝ) with hMdef
  have hN0 : 0 < N := by positivity
  have hM1 : (1 : ℝ) ≤ M := by
    have : 1 ≤ Mr n r := by
      unfold Mr
      calc 1 = n.choose 0 := by simp
        _ ≤ ∑ j ∈ Finset.range (r + 1), n.choose j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le _) (by simp)
    rw [hMdef]; exact_mod_cast this
  have hlz0 : ∀ z, 0 ≤ lz μ z := fun z =>
    Finset.sum_nonneg fun fg _ => mul_nonneg (hμ0 fg) (by split_ifs <;> norm_num)
  have hbdd : BddAbove (Set.range fun z : Bits n => lz μ z) := (Set.finite_range _).bddAbove
  have hlzL : ∀ z, lz μ z ≤ L := fun z => le_ciSup hbdd z
  have hL0 : 0 ≤ L := le_trans (hlz0 (fun _ => false)) (hlzL _)
  by_cases hLz : L = 0
  · rw [hLz, mul_zero, div_zero, mul_zero]; exact Nat.cast_nonneg T
  have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLz)
  -- an input point for each pair
  let x0 : (Bits n → Bits m) × (Bits n → Bits m) → Bits n := fun fg =>
    if h : ∃ z, fg.1 z ≠ fg.2 z then h.choose else (fun _ => false)
  have hx0 : ∀ fg : (Bits n → Bits m) × (Bits n → Bits m), fg.1 ≠ fg.2 →
      fg.1 (x0 fg) ≠ fg.2 (x0 fg) := by
    intro fg hne
    have h : ∃ z, fg.1 z ≠ fg.2 z := by
      by_contra hc; push_neg at hc; exact hne (funext hc)
    simp only [x0, dif_pos h]
    exact h.choose_spec
  have hDf : ∀ f ∈ F0, dnorm (Q.run (boolOracle f) - boolOracle f) ≤ ϵ := fun f hf => hD f hf
  have hϵ0 : 0 ≤ ϵ := by
    refine le_trans ?_ (hDf f₀ hf₀)
    unfold dnorm
    apply Real.sSup_nonneg
    rintro t ⟨k, ρ, -, rfl⟩
    exact Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  -- the weighted progress
  let W : ℕ → ℝ := fun t => ∑ fg, μ fg *
    (ip (Q.stateAfter (boolOracleU fg.1) (pairInput (x0 fg)) t)
      (Q.stateAfter (boolOracleU fg.2) (pairInput (x0 fg)) t)).re
  have hre1 : ∀ (v : (Bits n × Bits m) × A → ℂ), IsUnitVec v → (ip v v).re = 1 := by
    intro v hv
    unfold ip
    rw [Complex.re_sum]
    have : ∀ i, (star (v i) * v i).re = ‖v i‖ ^ 2 := by
      intro i
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [this]
    exact hv
  have hW0 : W 0 = 1 := by
    simp only [W]
    rw [← hμ1]
    apply Finset.sum_congr rfl; intro fg _
    have hs : Q.stateAfter (boolOracleU fg.2) (pairInput (x0 fg)) 0 =
        Q.stateAfter (boolOracleU fg.1) (pairInput (x0 fg)) 0 := rfl
    have hu : IsUnitVec (Q.stateAfter (boolOracleU fg.1) (pairInput (x0 fg)) 0) :=
      L40.unit_of_iso _ (L40.iso_isometry Q _ (L40.oracle_unitary fg.1) 0) _ (L40.unit_pairInput _)
    rw [hs, hre1 _ hu, mul_one]
  have hWT : W T ≤ 7 / 8 := by
    simp only [W]
    calc ∑ fg, μ fg * (ip (Q.stateAfter (boolOracleU fg.1) (pairInput (x0 fg)) T)
          (Q.stateAfter (boolOracleU fg.2) (pairInput (x0 fg)) T)).re
        ≤ ∑ fg, μ fg * (7 / 8) := by
          apply Finset.sum_le_sum; intro fg _
          by_cases hμz : μ fg = 0
          · rw [hμz]; simp
          · obtain ⟨h1, h2, hne⟩ := hμsupp fg hμz
            apply mul_le_mul_of_nonneg_left _ (hμ0 fg)
            have h38 := lemma_38 Q fg.1 fg.2 hne ϵ hϵ0 (by linarith) (hDf _ h1) (hDf _ h2) (x0 fg)
              (hx0 fg hne)
            have hre := Complex.re_le_norm (ip (Q.stateAfter (boolOracleU fg.1) (pairInput (x0 fg)) T)
              (Q.stateAfter (boolOracleU fg.2) (pairInput (x0 fg)) T))
            have hsq : Real.sqrt (2 * ϵ - ϵ ^ 2) ≤ 7 / 8 := by
              rw [Real.sqrt_le_left (by norm_num)]
              nlinarith
            linarith
      _ = 7 / 8 := by rw [← Finset.sum_mul, hμ1, one_mul]
  -- the per-query change
  have hstep : ∀ t < T, |W (t + 1) - W t| ≤ 2 * L * (N / M) := by
    intro t ht
    have hiso : (Q.isoAfter (boolOracleU f₀) t)ᴴ * Q.isoAfter (boolOracleU f₀) t = 1 :=
      L40.iso_isometry Q _ (L40.oracle_unitary f₀) t
    have hP : IsProj (Q.preProj f₀ t) := L40.proj_reindex _ _ (L40.proj_iso _ hiso)
    have hP0 : Q.preProj f₀ t ≠ 0 := by
      intro h0
      have h1 : Q.isoAfter (boolOracleU f₀) t * (Q.isoAfter (boolOracleU f₀) t)ᴴ = 0 := by
        unfold PureODProtocol.preProj PureODProtocol.preQueryProj at h0
        have := congrArg (reindex (regroup n m A).symm (regroup n m A).symm) h0
        simpa using this
      have h2 : (Q.isoAfter (boolOracleU f₀) t)ᴴ * Q.isoAfter (boolOracleU f₀) t *
          ((Q.isoAfter (boolOracleU f₀) t)ᴴ * Q.isoAfter (boolOracleU f₀) t) = 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q.isoAfter (boolOracleU f₀) t), h1]
        simp
      rw [hiso, Matrix.one_mul] at h2
      have := congrFun (congrFun h2 ((fun _ => false), (fun _ => false))) ((fun _ => false), (fun _ => false))
      simp at this
    have h37 := lemma_37 r (Q.preProj f₀ t) hP hP0 (C t) (hC t ht f₀ hf₀)
    -- nonnegativity of the Christoffel function
    have hΛ0 : ∀ z, 0 ≤ christoffel (C t) z := by
      intro z
      set e := regroup n m A
      have hrange : Q.preProj f₀ t *ᵥ (Q.stateAfter (boolOracleU f₀) (pairInput (m := m) (fun _ => false)) t ∘ e.symm) =
          Q.stateAfter (boolOracleU f₀) (pairInput (fun _ => false)) t ∘ e.symm := by
        unfold PureODProtocol.preProj PureODProtocol.preQueryProj
        rw [L40.reindex_mulVec]
        congr 1
        unfold PureODProtocol.stateAfter
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hiso, Matrix.mul_one]
      exact L40.christoffel_nonneg r _ hP (C t) (hC t ht f₀ hf₀) _
        (L40.unit_reindex e _ (L40.unit_of_iso _ hiso _ (L40.unit_pairInput _))) hrange z
    calc |W (t + 1) - W t|
        = |∑ fg, μ fg * ((ip (Q.stateAfter (boolOracleU fg.1) (pairInput (x0 fg)) (t + 1))
            (Q.stateAfter (boolOracleU fg.2) (pairInput (x0 fg)) (t + 1))).re -
          (ip (Q.stateAfter (boolOracleU fg.1) (pairInput (x0 fg)) t)
            (Q.stateAfter (boolOracleU fg.2) (pairInput (x0 fg)) t)).re)| := by
          simp only [W]
          rw [← Finset.sum_sub_distrib]
          congr 1
          apply Finset.sum_congr rfl; intro fg _; ring
      _ ≤ ∑ fg, μ fg * (2 * ∑ z : Bits n, if fg.1 z ≠ fg.2 z then christoffel (C t) z else 0) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          apply Finset.sum_le_sum; intro fg _
          rw [abs_mul, abs_of_nonneg (hμ0 fg)]
          by_cases hμz : μ fg = 0
          · rw [hμz]; simp
          · obtain ⟨h1, h2, -⟩ := hμsupp fg hμz
            exact mul_le_mul_of_nonneg_left
              (T2B.gpair_bound Q r F0 C hC t ht fg.1 fg.2 h1 h2 (x0 fg)) (hμ0 fg)
      _ = 2 * ∑ z : Bits n, christoffel (C t) z * lz μ z := by
          unfold lz
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro z _
          apply Finset.sum_congr rfl; intro fg _
          split_ifs <;> ring
      _ ≤ 2 * ∑ z : Bits n, christoffel (C t) z * L := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum; intro z _
          exact mul_le_mul_of_nonneg_left (hlzL z) (hΛ0 z)
      _ ≤ 2 * L * (N / M) := by
          rw [← Finset.sum_mul]
          have : (∑ z : Bits n, christoffel (C t) z) * L ≤ N / M * L :=
            mul_le_mul_of_nonneg_right h37 hL0
          nlinarith
  -- telescoping
  have htel : W 0 - W T ≤ ∑ t ∈ Finset.range T, |W (t + 1) - W t| := by
    have : W 0 - W T = ∑ t ∈ Finset.range T, (W t - W (t + 1)) := by
      rw [Finset.sum_range_sub']
    rw [this]
    apply Finset.sum_le_sum; intro t _
    rw [abs_sub_comm]
    exact le_abs_self _
  have hsum : ∑ t ∈ Finset.range T, |W (t + 1) - W t| ≤ T * (2 * L * (N / M)) := by
    calc ∑ t ∈ Finset.range T, |W (t + 1) - W t| ≤ ∑ t ∈ Finset.range T, 2 * L * (N / M) :=
          Finset.sum_le_sum fun t ht => hstep t (Finset.mem_range.mp ht)
      _ = T * (2 * L * (N / M)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfin : 1 / 8 ≤ T * (2 * L * (N / M)) := by linarith
  have hMpos : 0 < M := by linarith
  have key : 1 / 16 * (M / (N * L)) ≤ T := by
    rw [show 1 / 16 * (M / (N * L)) = M / (16 * N * L) by ring]
    rw [div_le_iff₀ (by positivity)]
    have : T * (2 * L * (N / M)) = 2 * T * L * N / M := by ring
    rw [this, le_div_iff₀ hMpos] at hfin
    nlinarith
  exact key

