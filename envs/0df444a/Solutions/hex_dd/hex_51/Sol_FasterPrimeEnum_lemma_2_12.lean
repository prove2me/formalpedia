-- Prove2me | solution 1 for FasterPrimeEnum.lemma_2_12
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:32:00.733063+00:00
-- url     : https://prove2.me/submissions/36c37308-36c8-4783-8fe5-29b079a79c54

import Mathlib

set_option autoImplicit false

namespace P2M_dd515a6a

theorem two_nonsq : ∀ n : ℤ, (2 : ℤ) ≠ n * n := by
  intro n h
  have h1 : n ≤ 1 := by nlinarith
  have h2 : -1 ≤ n := by nlinarith
  interval_cases n <;> omega

theorem norm_eq_zero_iff' (a : ℤ√(2)) : a.norm = 0 ↔ a = 0 :=
  Zsqrtd.norm_eq_zero two_nonsq a

instance instNoZeroDivisors : NoZeroDivisors (ℤ√(2)) :=
  ⟨fun {a b} hab => by
    have := congrArg Zsqrtd.norm hab
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero] at this
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl ((norm_eq_zero_iff' a).mp h)
    · exact Or.inr ((norm_eq_zero_iff' b).mp h)⟩

instance instIsDomain : IsDomain (ℤ√(2)) := NoZeroDivisors.to_isDomain _

theorem zsmul_re (c : ℤ) (z : ℤ√(2)) : (c • z).re = c * z.re := by
  rw [zsmul_eq_mul]; simp

theorem zsmul_im (c : ℤ) (z : ℤ√(2)) : (c • z).im = c * z.im := by
  rw [zsmul_eq_mul]; simp

/-- `ℤ√2 ≃ ℤ²` as `ℤ`-modules. -/
def equivFun : ℤ√(2) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun z := ![z.re, z.im]
  invFun f := ⟨f 0, f 1⟩
  map_add' x y := by
    ext i; fin_cases i <;> simp
  map_smul' c x := by
    ext i; fin_cases i <;> simp
  left_inv z := by simp
  right_inv f := by
    ext i; fin_cases i <;> simp

/-- The basis `1, √2` of `ℤ√2` over `ℤ`. -/
noncomputable def basis : Module.Basis (Fin 2) ℤ (ℤ√(2)) := Module.Basis.ofEquivFun equivFun

instance instFree : Module.Free ℤ (ℤ√(2)) := Module.Free.of_basis basis

instance instFinite : Module.Finite ℤ (ℤ√(2)) := Module.Finite.of_basis basis

theorem basis_repr (z : ℤ√(2)) (i : Fin 2) : basis.repr z i = ![z.re, z.im] i := rfl

theorem basis_zero : basis 0 = 1 := by
  simp [basis, equivFun]
  rfl

theorem basis_one : basis 1 = ⟨0, 1⟩ := by
  simp [basis, equivFun]

theorem algNorm_eq (z : ℤ√(2)) : Algebra.norm ℤ z = z.norm := by
  rw [Algebra.norm_eq_matrix_det basis, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, basis_repr, basis_zero, basis_one]
  simp [Zsqrtd.norm_def]

theorem exists_near (u m : ℤ) (hm : m ≠ 0) : ∃ q : ℤ, 2 * |u - q * m| ≤ |m| := by
  have h1 := Int.emod_add_ediv_mul u m
  have h2 := Int.emod_nonneg u hm
  have h3 := Int.emod_lt_abs u hm
  set r := u % m
  set q0 := u / m
  by_cases h : 2 * r ≤ |m|
  · refine ⟨q0, ?_⟩
    have : u - q0 * m = r := by linarith
    rw [this, abs_of_nonneg h2]
    exact h
  · rw [not_le] at h
    rcases lt_or_gt_of_ne hm with hneg | hpos
    · refine ⟨q0 - 1, ?_⟩
      have : u - (q0 - 1) * m = r + m := by linarith
      rw [this]
      rw [abs_of_neg hneg] at h h3 ⊢
      rw [abs_of_nonpos (by linarith)]
      linarith
    · refine ⟨q0 + 1, ?_⟩
      have : u - (q0 + 1) * m = r - m := by linarith
      rw [this]
      rw [abs_of_pos hpos] at h h3 ⊢
      rw [abs_of_nonpos (by linarith)]
      linarith

/-- `ℤ√2` is norm-Euclidean. -/
theorem euclid (α β : ℤ√(2)) (hβ : β ≠ 0) : ∃ q : ℤ√(2), |(α - q * β).norm| < |β.norm| := by
  set m := β.norm with hm_def
  have hm : m ≠ 0 := fun h => hβ ((norm_eq_zero_iff' β).mp h)
  set γ := α * star β with hγ
  obtain ⟨q1, hq1⟩ := exists_near γ.re m hm
  obtain ⟨q2, hq2⟩ := exists_near γ.im m hm
  refine ⟨⟨q1, q2⟩, ?_⟩
  set r1 := γ.re - q1 * m with hr1
  set r2 := γ.im - q2 * m with hr2
  have h1 : (α - ⟨q1, q2⟩ * β) * star β = ⟨r1, r2⟩ := by
    have hββ : β * star β = (m : ℤ√(2)) := (Zsqrtd.norm_eq_mul_conj β).symm
    rw [sub_mul, mul_assoc, hββ]
    ext <;> simp [hr1, hr2, γ]
  have key : (α - ⟨q1, q2⟩ * β).norm * m = r1 ^ 2 - 2 * r2 ^ 2 := by
    have h2 := congrArg Zsqrtd.norm h1
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj] at h2
    rw [h2, Zsqrtd.norm_def]
    ring
  set X := (α - ⟨q1, q2⟩ * β).norm
  have hr1' : 4 * r1 ^ 2 ≤ m ^ 2 := by
    have := mul_le_mul hq1 hq1 (by positivity) (abs_nonneg m)
    nlinarith [abs_mul_abs_self r1, abs_mul_abs_self m]
  have hr2' : 4 * r2 ^ 2 ≤ m ^ 2 := by
    have := mul_le_mul hq2 hq2 (by positivity) (abs_nonneg m)
    nlinarith [abs_mul_abs_self r2, abs_mul_abs_self m]
  have hXm : 2 * (|X| * |m|) ≤ m ^ 2 := by
    rw [← abs_mul, key]
    have he := sq_nonneg r1
    have hf := sq_nonneg r2
    rcases abs_cases (r1 ^ 2 - 2 * r2 ^ 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have hmpos : 0 < |m| := abs_pos.mpr hm
  have hm2 : m ^ 2 = |m| * |m| := by rw [abs_mul_abs_self]; ring
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith

/-- `ℤ√2` is a principal ideal domain. -/
instance instPID : IsPrincipalIdealRing (ℤ√(2)) := by
  constructor
  intro I
  classical
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hP : ∃ k : ℕ, ∃ y ∈ I, y ≠ 0 ∧ (Zsqrtd.norm y).natAbs = k := ⟨_, x, hxI, hx0, rfl⟩
  obtain ⟨β, hβI, hβ0, hβk⟩ := Nat.find_spec hP
  refine ⟨⟨β, ?_⟩⟩
  apply le_antisymm
  · intro α hα
    obtain ⟨q, hq⟩ := euclid α β hβ0
    have hmem : α - q * β ∈ I := I.sub_mem hα (I.mul_mem_left q hβI)
    by_cases h0 : α - q * β = 0
    · have : α = q * β := sub_eq_zero.mp h0
      rw [this]
      exact Submodule.smul_mem _ q (Submodule.mem_span_singleton_self β)
    · exfalso
      have hmin := Nat.find_min' hP ⟨α - q * β, hmem, h0, rfl⟩
      rw [← hβk] at hmin
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hq
      omega
  · rw [Submodule.span_le]
    simpa using hβI

/-- The index of a principal ideal is the absolute value of the norm of a generator. -/
theorem card_quot_span (θ : ℤ√(2)) :
    Nat.card (ℤ√(2) ⧸ Ideal.span {θ}) = θ.norm.natAbs := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton,
    algNorm_eq]

theorem pell_small (x y : ℤ) (hxy : x ^ 2 - 2 * y ^ 2 = 1) (h : 3 * |y| < 2 * x) :
    x = 1 ∧ y = 0 := by
  have hy0 : 0 ≤ |y| := abs_nonneg y
  have hx : 0 < x := by linarith
  have hsq : 9 * y ^ 2 < 4 * x ^ 2 := by
    have := mul_lt_mul'' h h (by positivity) (by positivity)
    nlinarith [abs_mul_abs_self y]
  have hy2 : y ^ 2 < 4 := by nlinarith
  have hyb : |y| < 2 := by nlinarith [abs_mul_abs_self y]
  have hy1 : y = 0 := by
    rcases abs_cases y with ⟨h1, _⟩ | ⟨h1, _⟩
    · have : y ≤ 1 := by linarith
      interval_cases y
      · rfl
      · exfalso
        have : x ^ 2 = 3 := by linarith
        have hx1 : x ≤ 1 ∨ 2 ≤ x := by omega
        rcases hx1 with hx1 | hx1 <;> nlinarith
    · have : -1 ≤ y := by linarith
      have : y < 0 := by linarith
      interval_cases y
      exfalso
      have : x ^ 2 = 3 := by linarith
      have hx1 : x ≤ 1 ∨ 2 ≤ x := by omega
      rcases hx1 with hx1 | hx1 <;> nlinarith
  subst hy1
  refine ⟨?_, rfl⟩
  have : x ^ 2 = 1 := by linarith
  have hx1 : x ≤ 1 := by nlinarith
  omega

theorem inj_aux (n a b c e x y : ℤ) (hn : 0 < n) (hab : a ^ 2 - 2 * b ^ 2 = n)
    (h1 : 0 < a + 2 * b) (h2 : 0 < a - 2 * b) (h3 : 0 < c + 2 * e) (h4 : 0 < c - 2 * e)
    (hxy : x ^ 2 - 2 * y ^ 2 = 1) (hc : c = x * a + 2 * y * b) (he : e = x * b + y * a) :
    x = 1 ∧ y = 0 := by
  have hA : 0 < a := by linarith
  have hC : 0 < c := by linarith
  have k1 : n * x = a * c - 2 * b * e := by rw [hc, he, ← hab]; ring
  have k2 : n * y = a * e - b * c := by rw [hc, he, ← hab]; ring
  apply pell_small x y hxy
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    have hpos : 0 < n * (2 * x - 3 * y) := by
      have : n * (2 * x - 3 * y) = 2 * (a * c - 2 * b * e) - 3 * (a * e - b * c) := by
        rw [← k1, ← k2]; ring
      rw [this]
      nlinarith [mul_pos h1 hC, mul_pos h1 h4, mul_pos hA h4]
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  · rw [abs_of_nonpos hy]
    have hpos : 0 < n * (2 * x + 3 * y) := by
      have : n * (2 * x + 3 * y) = 2 * (a * c - 2 * b * e) + 3 * (a * e - b * c) := by
        rw [← k1, ← k2]; ring
      rw [this]
      nlinarith [mul_pos h2 hC, mul_pos h2 h3, mul_pos hA h3]
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith

theorem strict_aux (n a b : ℤ) (hn : n % 2 = 1) (hab : a ^ 2 - 2 * b ^ 2 = n)
    (hd : 2 * |b| ≤ a) : 0 < a + 2 * b ∧ 0 < a - 2 * b := by
  have h1 : 0 ≤ a + 2 * b := by rcases abs_cases b with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have h2 : 0 ≤ a - 2 * b := by rcases abs_cases b with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  constructor
  · rcases h1.lt_or_eq with h | h
    · exact h
    · exfalso
      have ha : a = -2 * b := by linarith
      subst ha
      have : n = 2 * b ^ 2 := by linarith
      omega
  · rcases h2.lt_or_eq with h | h
    · exact h
    · exfalso
      have ha : a = 2 * b := by linarith
      subst ha
      have : n = 2 * b ^ 2 := by linarith
      omega

theorem unit32 : IsUnit (⟨3, -2⟩ : ℤ√(2)) :=
  isUnit_iff_exists_inv.mpr ⟨⟨3, 2⟩, by ext <;> simp⟩

theorem unit32' : IsUnit (⟨3, 2⟩ : ℤ√(2)) :=
  isUnit_iff_exists_inv.mpr ⟨⟨3, -2⟩, by ext <;> simp⟩

theorem unit11 : IsUnit (⟨1, 1⟩ : ℤ√(2)) :=
  isUnit_iff_exists_inv.mpr ⟨⟨-1, 1⟩, by ext <;> simp⟩

/-- Reduction into the fundamental domain `2|b| ≤ a` by multiplying with `(1 + √2)^{±2}`. -/
theorem reduce (n : ℤ) (hn : 0 < n) : ∀ (N : ℕ) (a b : ℤ), a ≤ N → 0 < a →
    a ^ 2 - 2 * b ^ 2 = n →
    ∃ c e : ℤ, c ^ 2 - 2 * e ^ 2 = n ∧ 2 * |e| ≤ c ∧
      Ideal.span {(⟨c, e⟩ : ℤ√(2))} = Ideal.span {(⟨a, b⟩ : ℤ√(2))} := by
  intro N
  induction N with
  | zero =>
    intro a b haN ha _
    exfalso
    push_cast at haN
    linarith
  | succ N ih =>
    intro a b haN ha hab
    by_cases hdom : 2 * |b| ≤ a
    · exact ⟨a, b, hab, hdom, rfl⟩
    · rw [not_le] at hdom
      push_cast at haN
      rcases le_total 0 b with hb | hb
      · rw [abs_of_nonneg hb] at hdom
        have hpos : 0 < 3 * a - 4 * b := by
          by_contra hcon
          rw [not_lt] at hcon
          nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 4 * b - 3 * a)
            (by linarith : (0 : ℤ) ≤ 4 * b + 3 * a)]
        obtain ⟨c, e, h1, h2, h3⟩ := ih (3 * a - 4 * b) (3 * b - 2 * a) (by linarith) hpos
          (by rw [← hab]; ring)
        refine ⟨c, e, h1, h2, ?_⟩
        rw [h3]
        have : (⟨3 * a - 4 * b, 3 * b - 2 * a⟩ : ℤ√(2)) = ⟨3, -2⟩ * ⟨a, b⟩ := by
          ext <;> simp <;> ring
        rw [this, Ideal.span_singleton_mul_left_unit unit32]
      · rw [abs_of_nonpos hb] at hdom
        have hpos : 0 < 3 * a + 4 * b := by
          by_contra hcon
          rw [not_lt] at hcon
          nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ -4 * b - 3 * a)
            (by linarith : (0 : ℤ) ≤ -4 * b + 3 * a)]
        obtain ⟨c, e, h1, h2, h3⟩ := ih (3 * a + 4 * b) (3 * b + 2 * a) (by linarith) hpos
          (by rw [← hab]; ring)
        refine ⟨c, e, h1, h2, ?_⟩
        rw [h3]
        have : (⟨3 * a + 4 * b, 3 * b + 2 * a⟩ : ℤ√(2)) = ⟨3, 2⟩ * ⟨a, b⟩ := by
          ext <;> simp
        rw [this, Ideal.span_singleton_mul_left_unit unit32']

theorem norm_mk (a b : ℤ) : (⟨a, b⟩ : ℤ√(2)).norm = a ^ 2 - 2 * b ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

end P2M_dd515a6a

open P2M_dd515a6a

theorem solution (n : ℕ) (hn : n % 2 = 1) :
    Set.BijOn (fun ab : ℤ × ℤ => Ideal.span {(⟨ab.1, ab.2⟩ : ℤ√(2))})
      {ab : ℤ × ℤ | ab.1 ^ 2 - 2 * ab.2 ^ 2 = (n : ℤ) ∧ 2 * |ab.2| ≤ ab.1}
      {I : Ideal (ℤ√(2)) | Nat.card (ℤ√(2) ⧸ I) = n} := by
  have hnpos : (0 : ℤ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hnodd : (n : ℤ) % 2 = 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- maps to
    rintro ⟨a, b⟩ ⟨hab, _⟩
    show Nat.card _ = n
    rw [card_quot_span, norm_mk]
    simp only at hab
    rw [hab]
    simp
  · -- injective
    rintro ⟨a, b⟩ ⟨hab, hdab⟩ ⟨c, e⟩ ⟨hce, hdce⟩ heq
    simp only at heq hab hdab hce hdce
    obtain ⟨s1, s2⟩ := strict_aux n a b hnodd hab hdab
    obtain ⟨s3, s4⟩ := strict_aux n c e hnodd hce hdce
    have hmem : (⟨c, e⟩ : ℤ√(2)) ∈ Ideal.span {(⟨a, b⟩ : ℤ√(2))} := by
      rw [heq]; exact Ideal.mem_span_singleton_self _
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
    have hnorm : r.norm = 1 := by
      have := congrArg Zsqrtd.norm hr
      rw [Zsqrtd.norm_mul, norm_mk a b, norm_mk c e, hab, hce] at this
      have h0 : (r.norm - 1) * n = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h | h
      · linarith
      · linarith
    obtain ⟨x, y⟩ := r
    have hxy : x ^ 2 - 2 * y ^ 2 = 1 := by rw [norm_mk x y] at hnorm; exact hnorm
    have hc : c = x * a + 2 * y * b := by
      have := congrArg Zsqrtd.re hr
      simp at this
      linarith
    have he : e = x * b + y * a := by
      have := congrArg Zsqrtd.im hr
      simp at this
      linarith
    obtain ⟨rfl, rfl⟩ := inj_aux n a b c e x y hnpos hab s1 s2 s3 s4 hxy hc he
    simp only [one_mul, mul_zero, zero_mul, add_zero] at hc he
    rw [hc, he]
  · -- surjective
    intro I hI
    simp only [Set.mem_ofPred_eq] at hI
    obtain ⟨θ, hθ⟩ := (IsPrincipalIdealRing.principal I).principal
    rw [Ideal.submodule_span_eq] at hθ
    subst hθ
    rw [card_quot_span] at hI
    obtain ⟨θ', hθ'span, hθ'norm⟩ : ∃ θ' : ℤ√(2), Ideal.span {θ'} = Ideal.span {θ} ∧
        θ'.norm = n := by
      rcases Int.natAbs_eq θ.norm with h | h
      · exact ⟨θ, rfl, by rw [h, hI]⟩
      · refine ⟨(⟨1, 1⟩ : ℤ√(2)) * θ, Ideal.span_singleton_mul_left_unit unit11 θ, ?_⟩
        rw [Zsqrtd.norm_mul, h, hI, norm_mk]
        ring
    obtain ⟨a, b⟩ := θ'
    have hab : a ^ 2 - 2 * b ^ 2 = n := by rw [norm_mk] at hθ'norm; exact hθ'norm
    have ha0 : a ≠ 0 := by
      rintro rfl
      nlinarith [sq_nonneg b]
    obtain ⟨a', b', ha', hab', hspan'⟩ : ∃ a' b' : ℤ, 0 < a' ∧ a' ^ 2 - 2 * b' ^ 2 = n ∧
        Ideal.span {(⟨a', b'⟩ : ℤ√(2))} = Ideal.span {(⟨a, b⟩ : ℤ√(2))} := by
      rcases lt_or_gt_of_ne ha0 with h | h
      · refine ⟨-a, -b, by linarith, by rw [← hab]; ring, ?_⟩
        have : (⟨-a, -b⟩ : ℤ√(2)) = (-1) * ⟨a, b⟩ := by ext <;> simp
        rw [this, Ideal.span_singleton_mul_left_unit isUnit_one.neg]
      · exact ⟨a, b, h, hab, rfl⟩
    obtain ⟨c, e, hce, hdom, hspan⟩ := reduce n hnpos a'.toNat a' b' (by omega) ha' hab'
    refine ⟨(c, e), ⟨hce, hdom⟩, ?_⟩
    simp only
    rw [hspan, hspan', hθ'span]
