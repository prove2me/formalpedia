-- Prove2me | solution 1 for OracleDistill.lemma_40
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:50:08.440645+00:00
-- url     : https://prove2.me/submissions/00900f6a-241e-40db-a79e-cb17d0455379

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Theorems.hex_9d.hex_0d.Thm_OracleDistill_lemma_35
import Theorems.hex_24.hex_54.Thm_OracleDistill_lemma_37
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

lemma pair_bound {n T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (Q : PureODProtocol (Bits n × Bits 1) A T) (r : ℕ)
    (C : ℕ → (Bits n → Bits 1) → Matrix (Kr n r) (Kr n r) ℂ)
    (hKLC : ∀ t < T, ∀ x : Bits n, KLC r (Q.preProj (groverFun x) t) (C t (groverFun x)))
    (t : ℕ) (ht : t < T) (x y : Bits n) (hxy : x ≠ y) :
    |(ip (Q.stateAfter (boolOracleU (groverFun x)) (pairInput x) (t + 1))
        (Q.stateAfter (boolOracleU (groverFun y)) (pairInput x) (t + 1))).re -
      (ip (Q.stateAfter (boolOracleU (groverFun x)) (pairInput x) t)
        (Q.stateAfter (boolOracleU (groverFun y)) (pairInput x) t)).re| ≤
      2 * (Real.sqrt (christoffel (C t (groverFun x)) x * christoffel (C t (groverFun y)) x) +
        Real.sqrt (christoffel (C t (groverFun x)) y * christoffel (C t (groverFun y)) y)) := by
  have hsucc : ∀ G : Matrix (Bits n × Bits 1) (Bits n × Bits 1) ℂ,
      Q.stateAfter G (pairInput x) (t + 1) =
        (uAt Q.U (t + 1) * (G ⊗ₖ (1 : Matrix A A ℂ))) *ᵥ Q.stateAfter G (pairInput x) t := by
    intro G
    simp only [PureODProtocol.stateAfter, PureODProtocol.isoAfter]
    rw [Matrix.mulVec_mulVec]
  rw [hsucc, hsucc, ip_mulVec2]
  have hM : (uAt Q.U (t + 1) * (boolOracleU (groverFun x) ⊗ₖ (1 : Matrix A A ℂ)))ᴴ *
      (uAt Q.U (t + 1) * (boolOracleU (groverFun y) ⊗ₖ (1 : Matrix A A ℂ))) =
      ((boolOracleU (groverFun x))ᴴ * boolOracleU (groverFun y)) ⊗ₖ (1 : Matrix A A ℂ) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (uAt Q.U (t + 1))ᴴ,
      uAt_unitary, Matrix.one_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hM]
  set e := regroup n 1 A with he
  set vx := Q.stateAfter (boolOracleU (groverFun x)) (pairInput x) t with hvx
  set vy := Q.stateAfter (boolOracleU (groverFun y)) (pairInput x) t with hvy
  have h1 : ip vx vy = ip (vx ∘ e.symm) (vy ∘ e.symm) := (ip_reindex e vx vy).symm
  have h2 : ip vx ((((boolOracleU (groverFun x))ᴴ * boolOracleU (groverFun y)) ⊗ₖ
        (1 : Matrix A A ℂ)) *ᵥ vy) =
      ip (vx ∘ e.symm) (reindex e e (((boolOracleU (groverFun x))ᴴ * boolOracleU (groverFun y)) ⊗ₖ
        (1 : Matrix A A ℂ)) *ᵥ (vy ∘ e.symm)) := by
    rw [reindex_mulVec, ip_reindex]
  have hiso : ∀ f : Bits n → Bits 1,
      (Q.isoAfter (boolOracleU f) t)ᴴ * Q.isoAfter (boolOracleU f) t = 1 :=
    fun f => iso_isometry Q _ (oracle_unitary f) t
  have hP : ∀ f : Bits n → Bits 1, IsProj (Q.preProj f t) := fun f =>
    proj_reindex _ _ (proj_iso _ (hiso f))
  have hunit : ∀ f : Bits n → Bits 1,
      IsUnitVec (Q.stateAfter (boolOracleU f) (pairInput x) t ∘ e.symm) := fun f =>
    unit_reindex e _ (unit_of_iso _ (hiso f) _ (unit_pairInput x))
  have hrange : ∀ f : Bits n → Bits 1,
      Q.preProj f t *ᵥ (Q.stateAfter (boolOracleU f) (pairInput x) t ∘ e.symm) =
        Q.stateAfter (boolOracleU f) (pairInput x) t ∘ e.symm := by
    intro f
    unfold PureODProtocol.preProj PureODProtocol.preQueryProj
    rw [← he, reindex_mulVec]
    congr 1
    unfold PureODProtocol.stateAfter
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hiso, Matrix.mul_one]
  have h39 := lemma_39 r (Q.preProj (groverFun x) t) (Q.preProj (groverFun y) t) (hP _) (hP _)
    (C t (groverFun x)) (C t (groverFun y)) (hKLC t ht x) (hKLC t ht y) _ _ (hunit _) (hunit _)
    (hrange _) (hrange _) (groverFun x) (groverFun y)
  rw [← he, ← hvx, ← hvy, ← h1, ← h2] at h39
  have hsum : (∑ z : Bits n, if groverFun x z ≠ groverFun y z then
      Real.sqrt (christoffel (C t (groverFun x)) z * christoffel (C t (groverFun y)) z) else 0) =
      Real.sqrt (christoffel (C t (groverFun x)) x * christoffel (C t (groverFun y)) x) +
        Real.sqrt (christoffel (C t (groverFun x)) y * christoffel (C t (groverFun y)) y) := by
    rw [Finset.sum_eq_add x y hxy]
    · rw [if_pos ((grover_ne x y x hxy).mpr (Or.inl rfl)),
        if_pos ((grover_ne x y y hxy).mpr (Or.inr rfl))]
    · intro c _ hc
      rw [if_neg]
      rw [grover_ne x y c hxy]
      push_neg
      exact hc
    · intro h; exact absurd (Finset.mem_univ x) h
    · intro h; exact absurd (Finset.mem_univ y) h
  rw [hsum] at h39
  calc |(ip vx ((((boolOracleU (groverFun x))ᴴ * boolOracleU (groverFun y)) ⊗ₖ
          (1 : Matrix A A ℂ)) *ᵥ vy)).re - (ip vx vy).re|
      = |(ip vx vy - ip vx ((((boolOracleU (groverFun x))ᴴ * boolOracleU (groverFun y)) ⊗ₖ
          (1 : Matrix A A ℂ)) *ᵥ vy)).re| := by
        rw [Complex.sub_re, abs_sub_comm]
    _ ≤ ‖ip vx vy - ip vx ((((boolOracleU (groverFun x))ᴴ * boolOracleU (groverFun y)) ⊗ₖ
          (1 : Matrix A A ℂ)) *ᵥ vy)‖ := Complex.abs_re_le_norm _
    _ ≤ _ := h39

end L40

/-- **Lemma 40** (Bound on change in average progress; arXiv:2609.31596v1, Lemma 40, p. 84). For any
`1 ≤ t ≤ T_OD`, the change in the average progress of the Grover pair tests caused by the `t`-th
query satisfies `|W̄(t+1) − W̄(t)| ≤ 4√(D_t/(M_r(N − 1)))`, `D_t = ∑_x Λ_{C_{t,f_x}}(x)` (F26).
Setting (Sec. F 2): a protocol on Grover oracles (`m = 1`) with purified ancilla whose pre-query
subspaces `P_{t,f_x}` satisfy the KLC for `r` errors with KL matrices `C_{t,f_x}`; `n ≥ 1`.
Indexing: the paper's query `t` is `t + 1` here (`t = 0, …, T−1`), `W̄(t)` is `avgProgress t`. -/
theorem solution {n T : ℕ} (hn : 1 ≤ n) {A : Type} [Fintype A] [DecidableEq A]
    (Q : PureODProtocol (Bits n × Bits 1) A T) (r : ℕ)
    (C : ℕ → (Bits n → Bits 1) → Matrix (Kr n r) (Kr n r) ℂ)
    (hKLC : ∀ t < T, ∀ x : Bits n, KLC r (Q.preProj (groverFun x) t) (C t (groverFun x)))
    (t : ℕ) (ht : t < T) :
    |Q.avgProgress (t + 1) - Q.avgProgress t| ≤
      4 * Real.sqrt ((∑ x : Bits n, christoffel (C t (groverFun x)) x) /
        ((Mr n r : ℝ) * ((2 : ℝ) ^ n - 1))) := by
  classical
  set N : ℝ := (2 : ℝ) ^ n with hN
  set M : ℝ := (Mr n r : ℝ) with hMdef
  set Λ : Bits n → Bits n → ℝ := fun y z => christoffel (C t (groverFun y)) z with hΛ
  set D : ℝ := ∑ x, Λ x x with hD
  have hN2 : 2 ≤ N := by
    rw [hN]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hN1 : 0 < N - 1 := by linarith
  have hM1 : 1 ≤ M := by
    rw [hMdef]
    have : 1 ≤ Mr n r := by
      unfold Mr
      calc 1 = n.choose 0 := by simp
        _ ≤ ∑ j ∈ Finset.range (r + 1), n.choose j :=
          Finset.single_le_sum (f := fun j => n.choose j) (fun _ _ => Nat.zero_le _) (by simp)
    exact_mod_cast this
  have hM0 : 0 < M := by linarith
  -- codespace facts
  have hiso : ∀ f : Bits n → Bits 1,
      (Q.isoAfter (boolOracleU f) t)ᴴ * Q.isoAfter (boolOracleU f) t = 1 :=
    fun f => L40.iso_isometry Q _ (L40.oracle_unitary f) t
  have hP : ∀ f : Bits n → Bits 1, IsProj (Q.preProj f t) := fun f =>
    L40.proj_reindex _ _ (L40.proj_iso _ (hiso f))
  have hunit : ∀ (f : Bits n → Bits 1) (x : Bits n),
      IsUnitVec (Q.stateAfter (boolOracleU f) (pairInput x) t ∘ (regroup n 1 A).symm) :=
    fun f x => L40.unit_reindex _ _ (L40.unit_of_iso _ (hiso f) _ (L40.unit_pairInput x))
  have hrange : ∀ (f : Bits n → Bits 1) (x : Bits n),
      Q.preProj f t *ᵥ (Q.stateAfter (boolOracleU f) (pairInput x) t ∘ (regroup n 1 A).symm) =
        Q.stateAfter (boolOracleU f) (pairInput x) t ∘ (regroup n 1 A).symm := by
    intro f x
    unfold PureODProtocol.preProj PureODProtocol.preQueryProj
    rw [L40.reindex_mulVec]
    congr 1
    unfold PureODProtocol.stateAfter
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hiso, Matrix.mul_one]
  have hΛ0 : ∀ y z, 0 ≤ Λ y z := fun y z =>
    L40.christoffel_nonneg r _ (hP _) _ (hKLC t ht y) _ (hunit _ y) (hrange _ y) z
  have hPne : ∀ y : Bits n, Q.preProj (groverFun y) t ≠ 0 := by
    intro y h0
    have h := hrange (groverFun y) y
    rw [h0, Matrix.zero_mulVec] at h
    have hu := hunit (groverFun y) y
    unfold IsUnitVec at hu
    rw [← h] at hu
    simp at hu
  have hL37 : ∀ y, ∑ z, Λ y z ≤ N / M := fun y =>
    lemma_37 r _ (hP _) (hPne y) _ (hKLC t ht y)
  have hpair := L40.pair_bound Q r C hKLC t ht
  -- the change of the average progress
  set R : ℕ → Bits n → Bits n → ℝ := fun s x y =>
    (ip (Q.stateAfter (boolOracleU (groverFun x)) (pairInput x) s)
      (Q.stateAfter (boolOracleU (groverFun y)) (pairInput x) s)).re with hR
  have hdiff : Q.avgProgress (t + 1) - Q.avgProgress t =
      (1 / (N * (N - 1))) * ∑ x : Bits n, ∑ y : Bits n,
        (if x = y then 0 else (R (t + 1) x y - R t x y)) := by
    unfold PureODProtocol.avgProgress
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [hR]
  rw [hdiff, abs_mul, abs_of_pos (by positivity)]
  have hbound : |∑ x : Bits n, ∑ y : Bits n, (if x = y then 0 else (R (t + 1) x y - R t x y))| ≤
      ∑ x : Bits n, ∑ y : Bits n, (if x = y then 0 else
        2 * (Real.sqrt (Λ x x * Λ y x) + Real.sqrt (Λ x y * Λ y y))) := by
    calc |∑ x : Bits n, ∑ y : Bits n, (if x = y then 0 else (R (t + 1) x y - R t x y))|
        ≤ ∑ x : Bits n, |∑ y : Bits n, (if x = y then 0 else (R (t + 1) x y - R t x y))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Bits n, ∑ y : Bits n, |(if x = y then 0 else (R (t + 1) x y - R t x y))| :=
          Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
          apply Finset.sum_le_sum; intro x _
          apply Finset.sum_le_sum; intro y _
          by_cases h : x = y
          · simp [h]
          · rw [if_neg h, if_neg h]
            exact hpair x y h
  -- Cauchy–Schwarz over the pairs
  have hcount : ∀ (c : Bits n → ℝ) (x : Bits n),
      ∑ y : Bits n, (if x = y then (0 : ℝ) else c x) = (N - 1) * c x := by
    intro c x
    have e : ∀ y, (if x = y then (0 : ℝ) else c x) = c x - (if x = y then c x else 0) := by
      intro y; split_ifs <;> ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq, if_pos (Finset.mem_univ x),
      Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (Bits n) : ℝ) = N := by rw [hN]; simp
    rw [this]; ring
  have hCS : ∀ (a b : Bits n → Bits n → ℝ), (∀ x y, 0 ≤ a x y) → (∀ x y, 0 ≤ b x y) →
      ∑ x : Bits n, ∑ y : Bits n, (if x = y then 0 else Real.sqrt (a x y * b x y)) ≤
        Real.sqrt (∑ x : Bits n, ∑ y : Bits n, (if x = y then 0 else a x y)) *
          Real.sqrt (∑ x : Bits n, ∑ y : Bits n, (if x = y then 0 else b x y)) := by
    intro a b ha hb
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Bits n × Bits n))
      (fun p => if p.1 = p.2 then 0 else Real.sqrt (a p.1 p.2))
      (fun p => if p.1 = p.2 then 0 else Real.sqrt (b p.1 p.2))
    rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_product, Finset.sum_product] at h
    have e1 : ∀ x y, ((if x = y then 0 else Real.sqrt (a x y)) *
        (if x = y then 0 else Real.sqrt (b x y))) =
        (if x = y then 0 else Real.sqrt (a x y * b x y)) := by
      intro x y; split_ifs
      · simp
      · rw [Real.sqrt_mul (ha x y)]
    have e2 : ∀ (c : Bits n → Bits n → ℝ), (∀ x y, 0 ≤ c x y) → ∀ x y,
        (if x = y then 0 else Real.sqrt (c x y)) ^ 2 = (if x = y then 0 else c x y) := by
      intro c hc x y; split_ifs
      · simp
      · rw [Real.sq_sqrt (hc x y)]
    simp only [e1, e2 a ha, e2 b hb] at h
    exact h
  have hS1 := hCS (fun x _ => Λ x x) (fun x y => Λ y x) (fun x _ => hΛ0 x x) (fun x y => hΛ0 y x)
  have hS2 := hCS (fun x y => Λ y y) (fun x y => Λ x y) (fun x y => hΛ0 y y) (fun x y => hΛ0 x y)
  have hA1 : ∑ x : Bits n, ∑ y : Bits n, (if x = y then (0 : ℝ) else Λ x x) = (N - 1) * D := by
    simp_rw [hcount (fun x => Λ x x)]
    rw [← Finset.mul_sum]
  have hA2 : ∑ x : Bits n, ∑ y : Bits n, (if x = y then (0 : ℝ) else Λ y y) = (N - 1) * D := by
    rw [Finset.sum_comm]
    have : ∀ y : Bits n, ∑ x : Bits n, (if x = y then (0 : ℝ) else Λ y y) = (N - 1) * Λ y y := by
      intro y
      have := hcount (fun y => Λ y y) y
      rw [← this]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : x = y
      · simp [h]
      · rw [if_neg h, if_neg (Ne.symm h)]
    simp_rw [this]
    rw [← Finset.mul_sum]
  have hB : ∀ (c : Bits n → Bits n → ℝ), (∀ x y, 0 ≤ c x y) → (∀ y, ∑ x, c x y ≤ N / M) →
      ∑ x : Bits n, ∑ y : Bits n, (if x = y then (0 : ℝ) else c x y) ≤ N * (N / M) := by
    intro c hc hcol
    calc ∑ x : Bits n, ∑ y : Bits n, (if x = y then (0 : ℝ) else c x y)
        ≤ ∑ x : Bits n, ∑ y : Bits n, c x y := by
          apply Finset.sum_le_sum; intro x _
          apply Finset.sum_le_sum; intro y _
          split_ifs
          · exact hc x y
          · exact le_refl _
      _ = ∑ y : Bits n, ∑ x : Bits n, c x y := Finset.sum_comm
      _ ≤ ∑ y : Bits n, N / M := Finset.sum_le_sum fun y _ => hcol y
      _ = N * (N / M) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have : (Fintype.card (Bits n) : ℝ) = N := by rw [hN]; simp
          rw [this]
  have hB1 := hB (fun x y => Λ y x) (fun x y => hΛ0 y x) (fun y => hL37 y)
  have hB2 : ∑ x : Bits n, ∑ y : Bits n, (if x = y then (0 : ℝ) else Λ x y) ≤ N * (N / M) := by
    calc ∑ x : Bits n, ∑ y : Bits n, (if x = y then (0 : ℝ) else Λ x y)
        ≤ ∑ x : Bits n, ∑ y : Bits n, Λ x y := by
          apply Finset.sum_le_sum; intro x _
          apply Finset.sum_le_sum; intro y _
          split_ifs
          · exact hΛ0 x y
          · exact le_refl _
      _ ≤ ∑ x : Bits n, N / M := Finset.sum_le_sum fun x _ => hL37 x
      _ = N * (N / M) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have : (Fintype.card (Bits n) : ℝ) = N := by rw [hN]; simp
          rw [this]
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun x _ => hΛ0 x x
  have hsplit : ∑ x : Bits n, ∑ y : Bits n, (if x = y then 0 else
        2 * (Real.sqrt (Λ x x * Λ y x) + Real.sqrt (Λ x y * Λ y y))) =
      2 * (∑ x : Bits n, ∑ y : Bits n, (if x = y then 0 else Real.sqrt (Λ x x * Λ y x)) +
        ∑ x : Bits n, ∑ y : Bits n, (if x = y then 0 else Real.sqrt (Λ y y * Λ x y))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · simp
    · rw [mul_comm (Λ x y) (Λ y y)]
  rw [hA1] at hS1
  rw [hA2] at hS2
  have hS1' : ∑ x : Bits n, ∑ y : Bits n, (if x = y then 0 else Real.sqrt (Λ x x * Λ y x)) ≤
      Real.sqrt ((N - 1) * D) * Real.sqrt (N * (N / M)) :=
    hS1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB1) (Real.sqrt_nonneg _))
  have hS2' : ∑ x : Bits n, ∑ y : Bits n, (if x = y then 0 else Real.sqrt (Λ y y * Λ x y)) ≤
      Real.sqrt ((N - 1) * D) * Real.sqrt (N * (N / M)) :=
    hS2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB2) (Real.sqrt_nonneg _))
  have key : Real.sqrt ((N - 1) * D) * Real.sqrt (N * (N / M)) =
      N * (N - 1) * Real.sqrt (D / (M * (N - 1))) := by
    rw [← Real.sqrt_mul (by positivity)]
    have : (N - 1) * D * (N * (N / M)) = (N * (N - 1)) ^ 2 * (D / (M * (N - 1))) := by
      field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  calc 1 / (N * (N - 1)) *
        |∑ x : Bits n, ∑ y : Bits n, (if x = y then 0 else (R (t + 1) x y - R t x y))|
      ≤ 1 / (N * (N - 1)) * (2 * (Real.sqrt ((N - 1) * D) * Real.sqrt (N * (N / M)) +
          Real.sqrt ((N - 1) * D) * Real.sqrt (N * (N / M)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc |∑ x : Bits n, ∑ y : Bits n, (if x = y then 0 else (R (t + 1) x y - R t x y))|
            ≤ _ := hbound
          _ = _ := hsplit
          _ ≤ _ := by linarith [hS1', hS2']
    _ = 4 * Real.sqrt (D / (M * (N - 1))) := by
        rw [key]
        field_simp
        ring

