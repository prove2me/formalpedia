-- Prove2me | solution 1 for WeldedTreeHard.proposition_2_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:48:24.631064+00:00
-- url     : https://prove2.me/submissions/115f4a81-06a2-405a-bcce-db4ba2b5d989

import Mathlib
import Definitions.hex_66.hex_ea.Def_WeldedTreeHard_Basic
import Theorems.hex_aa.hex_47.Thm_WeldedTreeHard_observation_2_5

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

open WeldedTreeHard

/-! ### Basis vectors and product vectors -/

private lemma p27_ket_inner {X : Type*} [Fintype X] [DecidableEq X] (J K : X) :
    inner ℂ (WeldedPath.ket J) (WeldedPath.ket K) = if J = K then (1 : ℂ) else 0 := by
  simp only [WeldedPath.ket, EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]

private lemma p27_inner_ketTensor {A X : Type*} [Fintype A] [Fintype X] (u u' : Hil A)
    (v v' : Hil X) :
    inner ℂ (ketTensor u v) (ketTensor u' v') = inner ℂ u u' * inner ℂ v v' := by
  simp only [ketTensor, PiLp.inner_apply, RCLike.inner_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### Erasing the record at `x` -/

/-- The database `I` with the record at `x` removed. -/
private def p27_erase {N : ℕ} (I : InjDb N) (x : Fin N) : InjDb N where
  toFun u := if u = x then none else I u
  invFun v := if I.symm v = some x then none else I.symm v
  inv a b := by
    have key : I.symm b = some a ↔ I a = some b := I.inv a b
    show (if I.symm b = some x then none else I.symm b) = some a ↔
      (if a = x then none else I a) = some b
    by_cases ha : a = x
    · subst ha
      by_cases hb : I.symm b = some a
      · simp [hb]
      · simp [hb]
    · by_cases hb : I.symm b = some x
      · simp only [hb, if_true, ha, if_false]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          have h2 := key.2 h
          rw [hb] at h2
          exact absurd (Option.some_injective _ h2).symm ha
      · simp only [hb, if_false, ha]
        exact key

private lemma p27_erase_apply {N : ℕ} (I : InjDb N) (x u : Fin N) :
    p27_erase I x u = if u = x then none else I u := rfl

private lemma p27_erase_symm_apply {N : ℕ} (I : InjDb N) (x v : Fin N) :
    (p27_erase I x).symm v = if I.symm v = some x then none else I.symm v := rfl

private lemma p27_fresh_apply {N : ℕ} {I : InjDb N} {x y : Fin N}
    (hx : I x = none) (hy : I.symm y = none) (u : Fin N) :
    I.addPair x y u = if u = x then some y else I u := by
  rw [InjDb.addPair, dif_pos ⟨hx, hy⟩]
  rfl

private lemma p27_fresh_unique {N : ℕ} {I J : InjDb N} {x y z : Fin N}
    (hx : I x = none) (hy : I.symm y = none) (hj : J x = none) (hz : J.symm z = none)
    (h : J.addPair x z = I.addPair x y) : J = I ∧ z = y := by
  have he (u : Fin N) := congrArg (fun K : InjDb N => K u) h
  simp only [p27_fresh_apply hj hz, p27_fresh_apply hx hy] at he
  constructor
  · apply PEquiv.ext
    intro u
    by_cases hu : u = x
    · rw [hu, hj, hx]
    · simpa only [if_neg hu] using he u
  · simpa using he x

private lemma p27_erase_x {N : ℕ} (I : InjDb N) (x : Fin N) : p27_erase I x x = none := by
  simp [p27_erase_apply]

private lemma p27_erase_symm_y {N : ℕ} (I : InjDb N) (x y : Fin N) (h : I x = some y) :
    (p27_erase I x).symm y = none := by
  have : I.symm y = some x := (I.eq_some_iff).mpr h
  simp [p27_erase_symm_apply, this]

private lemma p27_erase_addPair {N : ℕ} (I : InjDb N) (x y : Fin N) (h : I x = some y) :
    (p27_erase I x).addPair x y = I := by
  apply PEquiv.ext
  intro u
  rw [p27_fresh_apply (p27_erase_x I x) (p27_erase_symm_y I x y h), p27_erase_apply]
  by_cases hu : u = x
  · subst hu; simp [h]
  · simp [hu]

private lemma p27_size_erase {N : ℕ} (I : InjDb N) (x y : Fin N) (h : I x = some y) :
    I.size = (p27_erase I x).size + 1 := by
  unfold InjDb.size
  have hs : (Finset.univ.filter fun u => (I u).isSome) =
      insert x (Finset.univ.filter fun u => ((p27_erase I x) u).isSome) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hu : u = x
    · subst hu; simp [h]
    · rw [p27_erase_apply, if_neg hu]; simp [hu]
  rw [hs, Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, p27_erase_x]
  simp

private lemma p27_size_le {N : ℕ} (I : InjDb N) : I.size ≤ N := by
  unfold InjDb.size
  calc (Finset.univ.filter fun u => (I u).isSome).card ≤ (Finset.univ : Finset (Fin N)).card :=
        Finset.card_filter_le _ _
    _ = N := by simp

private lemma p27_card_free {N : ℕ} (J : InjDb N) :
    (Finset.univ.filter fun y => J.symm y = none).card = N - J.size := by
  have h1 : (Finset.univ.filter fun y => (J.symm y).isSome).card = J.size := by
    unfold InjDb.size
    symm
    refine Finset.card_bij (fun a ha => (J a).get (by simpa using ha)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : J.symm ((J a).get (by simpa using ha)) = some a :=
        (J.eq_some_iff).mpr (Option.some_get _).symm
      rw [this]
      rfl
    · intro a₁ ha₁ a₂ ha₂ he
      have h1 : J a₁ = some ((J a₁).get (by simpa using ha₁)) := (Option.some_get _).symm
      have h2 : J a₂ = some ((J a₁).get (by simpa using ha₁)) := by
        rw [he]; exact (Option.some_get _).symm
      have e1 := (J.eq_some_iff).mpr h1
      have e2 := (J.eq_some_iff).mpr h2
      rw [e1] at e2
      exact Option.some_injective _ e2
    · intro b hb
      have hb' : (J.symm b).isSome := by simpa using hb
      refine ⟨(J.symm b).get hb', ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have : J ((J.symm b).get hb') = some b :=
          (J.eq_some_iff).mp (Option.some_get _).symm
        rw [this]
        rfl
      · have : J ((J.symm b).get hb') = some b :=
          (J.eq_some_iff).mp (Option.some_get _).symm
        simp [this]
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (fun y => (J.symm y).isSome)
  have h3 : (Finset.univ.filter fun y => J.symm y = none) =
      (Finset.univ.filter fun y => ¬ (J.symm y).isSome) := by
    apply Finset.filter_congr
    intro y _
    simp [Option.isSome_iff_ne_none]
  rw [h3]
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  omega

/-! ### The plus states -/

private lemma p27_inner_ket_plus {N : ℕ} (J K : InjDb N) (x : Fin N) (hJ : J x = none)
    (hK : K x = none) : inner ℂ (WeldedPath.ket J) (plusState K x) = 0 := by
  rw [plusState, inner_smul_right, inner_sum, Finset.sum_eq_zero, mul_zero]
  intro z hz
  rw [p27_ket_inner, if_neg]
  intro e
  have hz' : K.symm z = none := (Finset.mem_filter.mp hz).2
  have := congrArg (fun L : InjDb N => L x) e
  simp only [p27_fresh_apply hK hz', if_true, hJ] at this
  exact absurd this (by simp)

private lemma p27_inner_plus_ket {N : ℕ} (J K : InjDb N) (x : Fin N) (hJ : J x = none)
    (hK : K x = none) : inner ℂ (plusState K x) (WeldedPath.ket J) = 0 := by
  rw [← inner_conj_symm, p27_inner_ket_plus J K x hJ hK, map_zero]

private lemma p27_inner_plus_plus_ne {N : ℕ} (J K : InjDb N) (x : Fin N) (hJ : J x = none)
    (hK : K x = none) (hne : J ≠ K) : inner ℂ (plusState J x) (plusState K x) = 0 := by
  rw [plusState, plusState, inner_smul_left, inner_smul_right, sum_inner, Finset.sum_eq_zero,
    mul_zero, mul_zero]
  intro y hy
  rw [inner_sum, Finset.sum_eq_zero]
  intro z hz
  rw [p27_ket_inner, if_neg]
  intro e
  exact hne (p27_fresh_unique hK (Finset.mem_filter.mp hz).2 hJ (Finset.mem_filter.mp hy).2 e).1

private lemma p27_inner_plus_self {N : ℕ} (J : InjDb N) (x : Fin N) (hJ : J x = none)
    (hm : 0 < N - J.size) : inner ℂ (plusState J x) (plusState J x) = 1 := by
  rw [plusState, inner_smul_left, inner_smul_right, sum_inner]
  have hsum : ∑ y ∈ Finset.univ.filter (fun y => J.symm y = none),
      inner ℂ (WeldedPath.ket (J.addPair x y))
        (∑ z ∈ Finset.univ.filter (fun y => J.symm y = none), WeldedPath.ket (J.addPair x z)) =
      ((Finset.univ.filter fun y => J.symm y = none).card : ℂ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem y hy]
    · rw [p27_ket_inner, if_pos rfl]; simp
    · intro z hz hne
      rw [p27_ket_inner, if_neg]
      intro e
      exact hne (p27_fresh_unique hJ (Finset.mem_filter.mp hy).2 hJ
        (Finset.mem_filter.mp hz).2 e.symm).2
  rw [hsum, p27_card_free]
  have hpos : (0 : ℝ) < ((N - J.size : ℕ) : ℝ) := by exact_mod_cast hm
  have hs : Real.sqrt ((N - J.size : ℕ) : ℝ) ^ 2 = ((N - J.size : ℕ) : ℝ) :=
    Real.sq_sqrt hpos.le
  have hne : Real.sqrt ((N - J.size : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [map_inv₀, Complex.conj_ofReal]
  have hc : ((N - J.size : ℕ) : ℂ) = ((Real.sqrt ((N - J.size : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, hs]; push_cast; rfl
  have hne' : ((Real.sqrt ((N - J.size : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
  rw [hc]
  field_simp

/-! ### The image of a database with a record at `x` -/

private lemma p27_T_apply {N : ℕ} (I : InjDb N) (x y : Fin N) (h : I x = some y) :
    (pC N x - 1) (WeldedPath.ket I) =
      ((Real.sqrt ((N - (p27_erase I x).size : ℕ) : ℝ))⁻¹ : ℂ) •
        (WeldedPath.ket (p27_erase I x) - plusState (p27_erase I x) x) := by
  have hobs := WeldedTreeHard.observation_2_5 N (p27_erase I x) x y (p27_erase_x I x)
    (p27_erase_symm_y I x y h)
  rw [p27_erase_addPair I x y h] at hobs
  rw [sub_apply, one_apply_eq_self, hobs, smul_sub]
  abel

private lemma p27_m_pos {N : ℕ} (I : InjDb N) (x y : Fin N) (h : I x = some y) :
    0 < N - (p27_erase I x).size := by
  have := p27_size_erase I x y h
  have := p27_size_le I
  omega

private lemma p27_T_inner_self {N : ℕ} (I : InjDb N) (x y : Fin N) (h : I x = some y) :
    inner ℂ ((pC N x - 1) (WeldedPath.ket I)) ((pC N x - 1) (WeldedPath.ket I)) =
      ((2 / ((N : ℝ) - I.size + 1) : ℝ) : ℂ) := by
  have hJx : (p27_erase I x) x = none := p27_erase_x I x
  have hsz : I.size = (p27_erase I x).size + 1 := p27_size_erase I x y h
  have hle : I.size ≤ N := p27_size_le I
  have hm := p27_m_pos I x y h
  rw [p27_T_apply I x y h, inner_smul_left, inner_smul_right]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, p27_ket_inner, if_pos rfl,
    p27_inner_ket_plus _ _ x hJx hJx, p27_inner_plus_ket _ _ x hJx hJx,
    p27_inner_plus_self _ x hJx hm]
  have hpos : (0 : ℝ) < ((N - (p27_erase I x).size : ℕ) : ℝ) := by exact_mod_cast hm
  have hs : Real.sqrt ((N - (p27_erase I x).size : ℕ) : ℝ) ^ 2 =
      ((N - (p27_erase I x).size : ℕ) : ℝ) := Real.sq_sqrt hpos.le
  have hne : Real.sqrt ((N - (p27_erase I x).size : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hcast : ((N - (p27_erase I x).size : ℕ) : ℝ) = (N : ℝ) - I.size + 1 := by
    rw [Nat.cast_sub (by omega), hsz]
    push_cast
    ring
  rw [map_inv₀, Complex.conj_ofReal, ← hcast]
  have hne' : ((Real.sqrt ((N - (p27_erase I x).size : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hne
  have hc : ((N - (p27_erase I x).size : ℕ) : ℂ) =
      ((Real.sqrt ((N - (p27_erase I x).size : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, hs]; push_cast; rfl
  push_cast
  rw [hc]
  field_simp
  ring

private lemma p27_T_orth {N : ℕ} (I I' : InjDb N) (x y : Fin N) (h : I x = some y)
    (h' : I' x = some y) (hne : I ≠ I') :
    inner ℂ ((pC N x - 1) (WeldedPath.ket I)) ((pC N x - 1) (WeldedPath.ket I')) = 0 := by
  have hJne : p27_erase I x ≠ p27_erase I' x := by
    intro e
    apply hne
    rw [← p27_erase_addPair I x y h, ← p27_erase_addPair I' x y h', e]
  have hJx := p27_erase_x I x
  have hJx' := p27_erase_x I' x
  rw [p27_T_apply I x y h, p27_T_apply I' x y h', inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, inner_sub_right, p27_ket_inner, if_neg hJne,
    p27_inner_ket_plus _ _ x hJx hJx', p27_inner_plus_ket _ _ x hJx' hJx,
    p27_inner_plus_plus_ne _ _ x hJx hJx' hJne]
  simp

/-! ### The main statement -/

theorem solution (N : ℕ) :
    (∀ (I : InjDb N) (x y : Fin N), I x = some y →
      ‖(pC N x - 1) (WeldedPath.ket I)‖ ^ 2 = 2 / ((N : ℝ) - I.size + 1)) ∧
    ∀ (W : Type) [Fintype W] [DecidableEq W] (x : Fin N) (r : ℕ), r ≤ N →
    ∀ ζ : Hil ((W × Fin N) × InjDb N),
      (∀ p, ζ p ≠ 0 → p.2 x = some p.1.2 ∧ p.2.size ≤ r) →
      ‖liftLast (pC N x - 1) ζ‖ ≤ Real.sqrt (2 / ((N : ℝ) - r + 1)) * ‖ζ‖ := by
  refine ⟨?_, ?_⟩
  · intro I x y h
    have h1 := p27_T_inner_self I x y h
    rw [inner_self_eq_norm_sq_to_K] at h1
    have h2 : ((‖(pC N x - 1) (WeldedPath.ket I)‖ ^ 2 : ℝ) : ℂ) =
        ((2 / ((N : ℝ) - I.size + 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]; exact h1
    exact Complex.ofReal_injective h2
  · intro W _ _ x r hr ζ hζ
    set T : Hil (InjDb N) →L[ℂ] Hil (InjDb N) := pC N x - 1 with hT
    set v : (W × Fin N) × InjDb N → Hil ((W × Fin N) × InjDb N) :=
      fun p => ketTensor (WeldedPath.ket p.1) (T (WeldedPath.ket p.2)) with hv
    have hΦ : liftLast T ζ = ∑ p, ζ p • v p := by
      simp only [liftLast, opTensor, ketBra, sum_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, one_apply_eq_self]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [WeldedPath.ket, EuclideanSpace.inner_single_left]
      simp [hv]
    have horth : ∀ p q, ζ p ≠ 0 → ζ q ≠ 0 → p ≠ q → inner ℂ (v p) (v q) = 0 := by
      intro p q hp hq hpq
      obtain ⟨hpx, _⟩ := hζ p hp
      obtain ⟨hqx, _⟩ := hζ q hq
      simp only [hv]
      rw [p27_inner_ketTensor, p27_ket_inner]
      split_ifs with h1
      · have h2 : p.2 ≠ q.2 := fun e => hpq (Prod.ext h1 e)
        rw [one_mul]
        have hqx' : q.2 x = some p.1.2 := by rw [h1]; exact hqx
        exact p27_T_orth p.2 q.2 x p.1.2 hpx hqx' h2
      · rw [zero_mul]
    have hself : ∀ p, ζ p ≠ 0 →
        inner ℂ (v p) (v p) = ((2 / ((N : ℝ) - p.2.size + 1) : ℝ) : ℂ) := by
      intro p hp
      obtain ⟨hpx, _⟩ := hζ p hp
      simp only [hv]
      rw [p27_inner_ketTensor, p27_ket_inner, if_pos rfl, one_mul]
      exact p27_T_inner_self p.2 x p.1.2 hpx
    have hinner : inner ℂ (liftLast T ζ) (liftLast T ζ) =
        ∑ p, ((‖ζ p‖ ^ 2 : ℝ) : ℂ) * inner ℂ (v p) (v p) := by
      rw [hΦ, sum_inner]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [inner_sum, Finset.sum_eq_single p]
      · rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
          Complex.ofReal_pow]
      · intro q _ hqp
        by_cases hp : ζ p = 0
        · simp [hp]
        by_cases hq : ζ q = 0
        · simp [hq]
        rw [inner_smul_left, inner_smul_right, horth p q hp hq (Ne.symm hqp)]
        simp
      · intro hcon
        exact absurd (Finset.mem_univ p) hcon
    have hden : (0 : ℝ) < (N : ℝ) - r + 1 := by
      have : (r : ℝ) ≤ N := by exact_mod_cast hr
      linarith
    have hc0 : (0 : ℝ) ≤ 2 / ((N : ℝ) - r + 1) := by positivity
    have hnorm : ‖liftLast T ζ‖ ^ 2 ≤ 2 / ((N : ℝ) - r + 1) * ‖ζ‖ ^ 2 := by
      have hre : ‖liftLast T ζ‖ ^ 2 = (inner ℂ (liftLast T ζ) (liftLast T ζ)).re := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [hre, hinner, Complex.re_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hp : ζ p = 0
      · simp [hp]
      rw [hself p hp]
      have hsz : p.2.size ≤ r := (hζ p hp).2
      have hsz' : ((p.2.size : ℕ) : ℝ) ≤ r := by exact_mod_cast hsz
      have hle : 2 / ((N : ℝ) - p.2.size + 1) ≤ 2 / ((N : ℝ) - r + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) hden
        linarith
      have hq : 0 ≤ ‖ζ p‖ ^ 2 := sq_nonneg _
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
      nlinarith
    calc ‖liftLast T ζ‖ = Real.sqrt (‖liftLast T ζ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 / ((N : ℝ) - r + 1) * ‖ζ‖ ^ 2) := Real.sqrt_le_sqrt hnorm
      _ = Real.sqrt (2 / ((N : ℝ) - r + 1)) * ‖ζ‖ := by
        rw [Real.sqrt_mul hc0, Real.sqrt_sq (norm_nonneg _)]
