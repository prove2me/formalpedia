-- Prove2me | solution 1 for QAdviceGoodCodes.corollary_A_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:53:52.330153+00:00
-- url     : https://prove2.me/submissions/18f681bd-a4c3-499a-ad47-4ad9e92e4cb5

import Mathlib
import Definitions.hex_96.hex_1f.Def_QAdviceGoodCodes_Codes

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QAdviceGoodCodes Polynomial

namespace QAA6

variable {F : Type} [Field F]

/-- If the Hasse derivatives of orders `< s` of `f` vanish at `a`, then `(X − a)^s ∣ f`. -/
theorem X_sub_C_pow_dvd (f : F[X]) (a : F) (s : ℕ)
    (h : ∀ j < s, (hasseDeriv j f).eval a = 0) : (X - C a) ^ s ∣ f := by
  have h1 : X ^ s ∣ taylor a f := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [taylor_coeff]
    exact h d hd
  obtain ⟨g, hg⟩ := h1
  have hf : f = taylor (-a) (taylor a f) := by
    rw [taylor_taylor, neg_add_cancel, taylor_zero]
  refine ⟨taylor (-a) g, ?_⟩
  rw [hf, hg, taylor_mul, taylor_pow, taylor_X, C_neg, ← sub_eq_add_neg]

/-- Hermite injectivity: a polynomial of degree `< s|T|` whose Hasse derivatives of orders `< s`
vanish at every point of `T` is zero. -/
theorem eq_zero_of_hasse (T : Finset F) (s : ℕ) (f : F[X])
    (hdeg : f.degree < ((s * T.card : ℕ) : WithBot ℕ))
    (h : ∀ i ∈ T, ∀ j < s, (hasseDeriv j f).eval i = 0) : f = 0 := by
  by_contra hf
  have hdvd : ∏ i ∈ T, (X - C i) ^ s ∣ f := by
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact ((pairwise_coprime_X_sub_C (K := F) (s := fun x : F => x)
        (fun x y hxy => hxy)) hab).pow
    · intro i hi
      exact X_sub_C_pow_dvd f i s (h i hi)
  have hdeg1 := natDegree_le_of_dvd hdvd hf
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C i).pow s)] at hdeg1
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, Finset.sum_const, smul_eq_mul] at hdeg1
  have hdeg2 : f.natDegree < s * T.card := by
    rw [degree_eq_natDegree hf] at hdeg
    exact_mod_cast hdeg
  have := Nat.mul_comm s T.card
  omega


/-- Hermite interpolation: on a finite set `T`, prescribed Hasse derivatives of orders `< s`
are attained by a polynomial of degree `< s|T|`. -/
theorem hermite_exists (T : Finset F) (s : ℕ) (v : T → Fin s → F) :
    ∃ f : F[X], f.degree < ((s * T.card : ℕ) : WithBot ℕ) ∧
      ∀ i : T, ∀ j : Fin s, (hasseDeriv (j : ℕ) f).eval (i : F) = v i j := by
  set m := s * T.card with hm
  let Φ : degreeLT F m →ₗ[F] (T → Fin s → F) :=
    { toFun := fun f i j => (hasseDeriv (j : ℕ) (f : F[X])).eval (i : F)
      map_add' := fun f g => by funext i j; simp
      map_smul' := fun c f => by funext i j; simp }
  haveI : FiniteDimensional F (degreeLT F m) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv F m).symm
  have hdim : Module.finrank F (degreeLT F m) = Module.finrank F (T → Fin s → F) := by
    rw [LinearEquiv.finrank_eq (degreeLTEquiv F m), Module.finrank_fin_fun,
      Module.finrank_pi_fintype]
    simp [Module.finrank_fin_fun, hm, mul_comm]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hf' : ∀ i ∈ T, ∀ j < s, (hasseDeriv j (f : F[X])).eval i = 0 := by
      intro i hi j hj
      have := congrFun (congrFun hf ⟨i, hi⟩) ⟨j, hj⟩
      simpa [Φ] using this
    have hdeg : (f : F[X]).degree < ((s * T.card : ℕ) : WithBot ℕ) := mem_degreeLT.mp f.2
    have h0 := eq_zero_of_hasse T s (f : F[X]) hdeg hf'
    exact Subtype.ext h0
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  obtain ⟨f, hf⟩ := hsurj v
  refine ⟨f, mem_degreeLT.mp f.2, fun i j => ?_⟩
  have := congrFun (congrFun hf i) j
  simpa [Φ] using this

end QAA6

open QAA6 in
theorem solution (F : Type) [Field F] [Fintype F] [DecidableEq F] (s : ℕ) (hs : 1 ≤ s)
    (k : ℕ) (hk0 : 0 < k) (hk : k < s * Fintype.card F) :
    HasDistance (dual (multCodeAll s F k)) (((k : ℝ) + 1) / s) := by
  intro c₁ hc₁ c₂ hc₂ hne
  set c := c₁ - c₂ with hcdef
  have hc : ∀ c'' ∈ multCodeAll s F k, wdot c c'' = 0 := by
    intro c'' h''
    have e1 := hc₁ c'' h''
    have e2 := hc₂ c'' h''
    unfold wdot at e1 e2 ⊢
    simp only [hcdef, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, e1, e2, sub_zero]
  set T : Finset F := Finset.univ.filter (fun i => c i ≠ 0) with hT
  have hhw : hw c = T.card := rfl
  rw [hhw]
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  rw [div_le_iff₀ hspos]
  suffices h : k + 1 ≤ T.card * s by
    have : ((k + 1 : ℕ) : ℝ) ≤ ((T.card * s : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith
  by_contra hlt
  push_neg at hlt
  have hle : s * T.card ≤ k := by rw [mul_comm]; omega
  have hc0 : c ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨i0, j0, hij⟩ : ∃ i j, c i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hc0 (funext fun i => funext fun j => h i j)
  have hi0 : i0 ∈ T := by
    rw [hT, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h => hij ?_⟩
    rw [h]; rfl
  let v : T → Fin s → F := fun i j => if (i : F) = i0 ∧ j = j0 then 1 else 0
  obtain ⟨f, hfdeg, hf⟩ := hermite_exists T s v
  have hfk : f ∈ degreeLT F k := by
    rw [mem_degreeLT]
    calc f.degree < ((s * T.card : ℕ) : WithBot ℕ) := hfdeg
      _ ≤ (k : WithBot ℕ) := by exact_mod_cast hle
  have hmem : multEnc s (fun y : F => y) f ∈ multCodeAll s F k := ⟨f, hfk, rfl⟩
  have h0 := hc _ hmem
  have hterm : ∀ i : F, ∀ j : Fin s, c i j * (multEnc s (fun y : F => y) f) i j =
      if i = i0 ∧ j = j0 then c i0 j0 else 0 := by
    intro i j
    by_cases hi : i ∈ T
    · have := hf ⟨i, hi⟩ j
      simp only [multEnc]
      rw [this]
      simp only [v]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; ring
      · ring
    · have hci : c i = 0 := by
        rw [hT, Finset.mem_filter] at hi
        push_neg at hi
        exact hi (Finset.mem_univ _)
      rw [hci]
      have : ¬ (i = i0 ∧ j = j0) := fun h => hi (h.1 ▸ hi0)
      rw [if_neg this]
      simp
  unfold wdot at h0
  simp_rw [hterm] at h0
  simp only [ite_and] at h0
  rw [Fintype.sum_eq_single i0 (fun x hx => by simp [hx])] at h0
  simp at h0
  exact hij h0
