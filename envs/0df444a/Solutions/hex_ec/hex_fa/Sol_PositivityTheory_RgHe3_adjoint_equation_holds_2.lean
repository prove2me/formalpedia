-- Prove2me | solution 2 for PositivityTheory.RgHe3.adjoint_equation_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T23:08:35.43999+00:00
-- url     : https://prove2.me/submissions/07e4f116-8ce7-434b-abe5-2949da02b1e3

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_d8.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_SmoothTranslates_AdjointEquationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS AdjointEquation
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem jm_sq_aux {m : ℕ} (ε : Fin m → Bool) : Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = 1 := by
  ext i j
  simp only [Formalism.REAL.Jm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp_all

theorem ujset_aux {m : ℕ} (ε : Fin m → Bool) (g : Matrix (Fin m) (Fin m) ℂ) (hg : g ∈ UJset ε) :
    IsUnit g.det ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ g⁻¹ ∈ UJset ε := by
  have h : gᴴ * Formalism.REAL.Jm ε * g = Formalism.REAL.Jm ε := hg
  have hJ := jm_sq_aux ε
  have hdJ : (Formalism.REAL.Jm ε).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hJ
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hdg : g.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, mul_zero] at this
    exact hdJ this.symm
  have hu : IsUnit g.det := isUnit_iff_ne_zero.2 hdg
  refine ⟨hu, Matrix.mul_nonsing_inv g hu, Matrix.nonsing_inv_mul g hu, ?_⟩
  show (g⁻¹)ᴴ * Formalism.REAL.Jm ε * g⁻¹ = Formalism.REAL.Jm ε
  conv_lhs => rw [← h]
  rw [show (g⁻¹)ᴴ * (gᴴ * Formalism.REAL.Jm ε * g) * g⁻¹ =
      ((g * g⁻¹)ᴴ) * Formalism.REAL.Jm ε * (g * g⁻¹) by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_nonsing_inv g hu, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem actM_single_aux2 {m : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
    (E : Fin m → Fin m → Module.End ℂ M) (i j : Fin m) :
    actM E (Matrix.single i j 1) = E i j := by
  unfold actM
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Matrix.single_apply, Ne.symm hb]
  · simp
  · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [Matrix.single_apply, Ne.symm ha]
  · simp

theorem uj_mul_aux {m : ℕ} {ε : Fin m → Bool} {a b : Matrix (Fin m) (Fin m) ℂ} (ha : a ∈ UJset ε)
    (hb : b ∈ UJset ε) : a * b ∈ UJset ε := by
  have ha' : aᴴ * Formalism.REAL.Jm ε * a = Formalism.REAL.Jm ε := ha
  have hb' : bᴴ * Formalism.REAL.Jm ε * b = Formalism.REAL.Jm ε := hb
  show (a * b)ᴴ * Formalism.REAL.Jm ε * (a * b) = Formalism.REAL.Jm ε
  rw [Matrix.conjTranspose_mul, show bᴴ * aᴴ * Formalism.REAL.Jm ε * (a * b) =
    bᴴ * (aᴴ * Formalism.REAL.Jm ε * a) * b by simp only [Matrix.mul_assoc], ha', hb']

theorem uj_exp_aux {m : ℕ} {ε : Fin m → Bool} {Y : Matrix (Fin m) (Fin m) ℂ} (hY : inG ε Y) :
    NormedSpace.exp Y ∈ UJset ε := by
  show (NormedSpace.exp Y)ᴴ * Formalism.REAL.Jm ε * NormedSpace.exp Y = Formalism.REAL.Jm ε
  have hJ := jm_sq_aux ε
  have hY' : Yᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * Y = 0 := hY
  have hYH : Yᴴ = Formalism.REAL.Jm ε * -Y * (Formalism.REAL.Jm ε)⁻¹ := by
    have hJi : (Formalism.REAL.Jm ε)⁻¹ = Formalism.REAL.Jm ε := Matrix.inv_eq_left_inv hJ
    have h1 : Yᴴ * Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = -(Formalism.REAL.Jm ε * Y) * Formalism.REAL.Jm ε := by
      rw [eq_neg_of_add_eq_zero_left hY']
    rw [Matrix.mul_assoc, hJ, Matrix.mul_one] at h1
    rw [h1, hJi, Matrix.mul_neg, Matrix.neg_mul]
  have hJu : IsUnit (Formalism.REAL.Jm ε) := ⟨⟨_, _, hJ, hJ⟩, rfl⟩
  have hJi : (Formalism.REAL.Jm ε)⁻¹ = Formalism.REAL.Jm ε := Matrix.inv_eq_left_inv hJ
  rw [← Matrix.exp_conjTranspose, hYH, Matrix.exp_conj _ _ hJu, hJi,
    Matrix.mul_assoc (Formalism.REAL.Jm ε * NormedSpace.exp (-Y)) (Formalism.REAL.Jm ε) (Formalism.REAL.Jm ε), hJ,
    Matrix.mul_one, Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _ (Commute.refl Y).neg_left, neg_add_cancel,
    NormedSpace.exp_zero, Matrix.mul_one]

theorem inG_rsmul_aux {m : ℕ} {ε : Fin m → Bool} {X : Matrix (Fin m) (Fin m) ℂ} (hX : inG ε X) (t : ℝ) :
    inG ε ((t : ℂ) • X) := by
  have hX' : Xᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * X = 0 := hX
  show ((t : ℂ) • X)ᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * ((t : ℂ) • X) = 0
  have hs : star (t : ℂ) = t := Complex.conj_ofReal t
  rw [Matrix.conjTranspose_smul, hs, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX', smul_zero]

theorem inG_conj_aux {m : ℕ} {ε : Fin m → Bool} {g X : Matrix (Fin m) (Fin m) ℂ} (hg : g ∈ UJset ε)
    (hX : inG ε X) : inG ε (g * X * g⁻¹) := by
  obtain ⟨hu, h1, h2, hi⟩ := ujset_aux ε g hg
  have hg' : gᴴ * Formalism.REAL.Jm ε * g = Formalism.REAL.Jm ε := hg
  have hi' : (g⁻¹)ᴴ * Formalism.REAL.Jm ε * g⁻¹ = Formalism.REAL.Jm ε := hi
  have hX' : Xᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * X = 0 := hX
  have e1 : gᴴ * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * g⁻¹ := by
    calc gᴴ * Formalism.REAL.Jm ε = gᴴ * Formalism.REAL.Jm ε * (g * g⁻¹) := by rw [h1, Matrix.mul_one]
      _ = (gᴴ * Formalism.REAL.Jm ε * g) * g⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Formalism.REAL.Jm ε * g⁻¹ := by rw [hg']
  have e2 : (g⁻¹)ᴴ * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * g := by
    calc (g⁻¹)ᴴ * Formalism.REAL.Jm ε = (g⁻¹)ᴴ * Formalism.REAL.Jm ε * (g⁻¹ * g) := by rw [h2, Matrix.mul_one]
      _ = ((g⁻¹)ᴴ * Formalism.REAL.Jm ε * g⁻¹) * g := by simp only [Matrix.mul_assoc]
      _ = Formalism.REAL.Jm ε * g := by rw [hi']
  show (g * X * g⁻¹)ᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * (g * X * g⁻¹) = 0
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc (g⁻¹)ᴴ * (Xᴴ * gᴴ) * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * (g * X * g⁻¹)
      = (g⁻¹)ᴴ * Xᴴ * (gᴴ * Formalism.REAL.Jm ε) + Formalism.REAL.Jm ε * g * X * g⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (g⁻¹)ᴴ * (Xᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * X) * g⁻¹ := by
        rw [e1, ← e2]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hX', Matrix.mul_zero, Matrix.zero_mul]

theorem actM_lin_aux {m : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
    (E : Fin m → Fin m → Module.End ℂ M) (A B : Matrix (Fin m) (Fin m) ℂ) (c : ℂ) :
    actM E (A + c • B) = actM E A + c • actM E B := by
  simp only [actM, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]
theorem solution : AdEq := by
  intro n ε H _ _ _ ρ hρ g hg
  have hspec := (exists_smoothDerived ε ρ).choose_spec.choose_spec
  have hmem : ∀ v : H, v ∈ smD ε ρ ↔ IsSmoothVecU ε ρ v := hspec.1
  have hDer : IsDerivedOn ε ρ (smD ε ρ) (smE ε ρ) := (hspec.2 hρ).2
  obtain ⟨⟨hρ1, hρm⟩, -, -⟩ := hρ
  obtain ⟨hu, hg1, hg2, hgi⟩ := ujset_aux ε g hg
  have hsm : ∀ v ∈ smD ε ρ, ρ g v ∈ smD ε ρ := by
    intro v hv
    rw [hmem] at hv ⊢
    intro g₀ hg₀
    obtain ⟨U, F, hUo, hgU, hF, hfF⟩ := hv (g₀ * g) (uj_mul_aux hg₀ hg)
    let rg : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun h => h * g
        map_add' := fun a b => Matrix.add_mul a b g
        map_smul' := fun c a => Matrix.smul_mul c a g }
    refine ⟨(fun h => h * g) ⁻¹' U, fun h => F (h * g), hUo.preimage rg.continuous, hgU,
      hF.comp rg.contDiff.contDiffOn (fun h hh => hh), fun h hh hhJ => ?_⟩
    show ρ h (ρ g v) = F (h * g)
    rw [← hfF (h * g) hh (uj_mul_aux hhJ hg)]
    show ρ h (ρ g v) = ρ (h * g) v
    rw [hρm h hhJ g hg]; rfl
  let T' : Module.End ℂ (smD ε ρ) := LinearMap.restrict (ρ g).toLinearMap hsm
  have hT' : ∀ x, (T' x : H) = ρ g x := fun x => rfl
  have hkey : ∀ Y, inG ε Y → ∀ x, T' (actM (smE ε ρ) Y x) = actM (smE ε ρ) (g * Y * g⁻¹) (T' x) := by
    intro Y hY x
    apply Subtype.ext
    have hd1 := hDer.deriv (g * Y * g⁻¹) (inG_conj_aux hg hY) (T' x)
    have hd2 := ((ρ g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hDer.deriv Y hY x)
    have hfun : (fun t : ℝ => ρ (NormedSpace.exp ((t : ℂ) • (g * Y * g⁻¹))) ((T' x : smD ε ρ) : H)) =
        (⇑(ρ g) ∘ fun t : ℝ => ρ (NormedSpace.exp ((t : ℂ) • Y)) (x : H)) := by
      funext t
      have hE : NormedSpace.exp ((t : ℂ) • Y) ∈ UJset ε := uj_exp_aux (inG_rsmul_aux hY t)
      have hc : (t : ℂ) • (g * Y * g⁻¹) = g * ((t : ℂ) • Y) * g⁻¹ := by
        simp only [Matrix.mul_smul, Matrix.smul_mul]
      rw [hc, Matrix.exp_conj _ _ ((Matrix.isUnit_iff_isUnit_det g).2 hu), hT']
      have hgE : g * NormedSpace.exp ((t : ℂ) • Y) * g⁻¹ ∈ UJset ε := uj_mul_aux (uj_mul_aux hg hE) hgi
      have e1 := hρm _ hgE g hg
      have e2 := hρm g hg _ hE
      rw [Matrix.mul_assoc _ g⁻¹ g, hg2, Matrix.mul_one] at e1
      show ρ (g * NormedSpace.exp ((t : ℂ) • Y) * g⁻¹) (ρ g x) = ρ g (ρ (NormedSpace.exp ((t : ℂ) • Y)) x)
      rw [← ContinuousLinearMap.comp_apply, ← e1, e2]; rfl
    rw [hfun] at hd1
    rw [hT']
    exact hd2.unique hd1
  refine ⟨T', hT', fun X x => ?_⟩
  have hdec := SmDerA.cpart_decomp ε X
  have hA := SmDerA.inG_cpart1 ε X
  have hB := SmDerA.inG_cpart2 ε X
  have hconj : g * X * g⁻¹ = g * S7.cpart1 ε X * g⁻¹ + Complex.I • (g * S7.cpart2 ε X * g⁻¹) := by
    conv_lhs => rw [hdec]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj, actM_lin_aux]
  conv_lhs => rw [hdec]
  rw [actM_lin_aux, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hkey _ hA, hkey _ hB,
    LinearMap.add_apply, LinearMap.smul_apply]

