-- Prove2me | solution 1 for LevelTowerAlt.exists_lift_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:31:45.003798+00:00
-- url     : https://prove2.me/submissions/bba6dd01-434d-4f32-adf6-670c74f76a36

import Mathlib
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_d0.hex_9a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideRest
import Definitions.hex_4b.hex_a1.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalZeroOfMem
import Theorems.hex_7a.hex_4c.Thm_LevelTowerAlt_aeval_zero_of_mem
import Theorems.hex_d5.hex_41.Thm_LevelTowerAlt_hom_X
import Theorems.hex_2e.hex_39.Thm_LevelTowerAlt_exists_homog
import Theorems.hex_ea.hex_2b.Thm_LevelTowerAlt_le_mCoordIdeal
import Theorems.hex_1c.hex_78.Thm_LevelTowerAlt_aeval_hom
import Theorems.hex_db.hex_4b.Thm_LevelTowerAlt_hom_eq_aeval
import Theorems.hex_8f.hex_ee.Thm_LevelTowerAlt_exists_val
import Theorems.hex_5d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_isMultiHomogIdeal_e52032a6c383
import Theorems.hex_1f.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_mCoordIdeal_ratioPt_f0fad8b56985
import Theorems.hex_f8.hex_76.Thm_PositivityTheory_HtPt_Gf_mem_mCoordIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo PositivityTheory.HtPt
open GroundTheory.Heights₂.Heights.CoordinateConeArithVar
open LevelTowerAlt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {K' : Type} [Fintype K'] {J' : K' → Type} [∀ k, Fintype (J' k)]
namespace LevelTowerAlt
theorem _root_.solution {Ω L : Type} [Field Ω] [Field L] (y' : (Σ k, J' k) → Ω) (bk : K → K')
    (bx : ∀ k, J k ≃ J' (bk k)) (hbk : Function.Injective bk) (hy' : ∀ k, ∃ x, y' ⟨k, x⟩ ≠ 0)
    (w : (Σ k, J k) → L) (c : ∀ k, J k) (hc : ∀ k, w ⟨k, c k⟩ = 1)
    (hle : mCoordIdeal (fun p : Σ k, J k => y' ⟨bk p.1, bx p.1 p.2⟩) ≤ mCoordIdeal w) :
    ∃ (k₀ L₁ : Type) (_ : Field k₀) (_ : Field L₁) (σ : k₀ →+* L) (_ : Algebra k₀ L₁) (_ : Module.Finite k₀ L₁)
      (w₀ : (Σ k, J k) → k₀) (w' : (Σ k, J' k) → L₁), (∀ p, σ (w₀ p) = w p) ∧
      (∀ p : Σ k, J k, w' ⟨bk p.1, bx p.1 p.2⟩ = algebraMap k₀ L₁ (w₀ p)) ∧ (∀ k, ∃ x, w' ⟨k, x⟩ ≠ 0) ∧
      mCoordIdeal y' ≤ mCoordIdeal w' := by
  classical
  set z : (Σ k, J k) → Ω := fun p => y' ⟨bk p.1, bx p.1 p.2⟩ with hz
  have hzc : ∀ k, z ⟨k, c k⟩ ≠ 0 := fun k h0 => by
    obtain ⟨d, hd⟩ := hom_X (J := J) ⟨k, c k⟩
    have := aeval_zero_of_mem (hle (Gf.mem_mCoordIdeal hd (by rw [aeval_X, h0])))
    rw [aeval_X, hc] at this
    exact one_ne_zero this
  let φ : MRing J →+* Ω := (aeval (ratioPt z c) : MRing J →ₐ[ℤ] Ω)
  let ψ : MRing J →+* L := (aeval w : MRing J →ₐ[ℤ] L)
  have hker : ∀ f, φ f = 0 → ψ f = 0 := fun f hf => by
    obtain ⟨d, h, hh, e⟩ := exists_homog c f
    have h1 : aeval (ratioPt z c) h = 0 := (e Ω _ fun k => div_self (hzc k)).trans hf
    have h2 := Gf.mem_mCoordIdeal hh h1
    rw [← mCoordIdeal_ratioPt z c hzc] at h2
    exact (e L w hc).symm.trans (aeval_zero_of_mem (hle h2))
  let q : Ideal (MRing J) := RingHom.ker ψ
  have : q.IsPrime := RingHom.ker_isPrime ψ
  have hu : ∀ s : q.primeCompl, IsUnit (φ s) := fun s => IsUnit.mk0 _ fun h => s.2 (hker _ h)
  let f : Localization.AtPrime q →+* Ω := IsLocalization.lift hu
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have hf : ∀ g, f (algebraMap _ _ g) = φ g := fun g => IsLocalization.lift_eq hu g
  have hφA : ∀ g, φ g ∈ A := fun g => hf g ▸ hA _
  let φA : MRing J →+* A := φ.codRestrict A.toSubring hφA
  have hφA' : ∀ g, φA g = f.codRestrict A.toSubring hA (algebraMap _ _ g) := fun g => Subtype.ext (hf g).symm
  let θ : MRing J →+* IsLocalRing.ResidueField A := (IsLocalRing.residue A).comp φA
  have hθ : ∀ g, θ g = 0 ↔ g ∈ q := fun g => by
    change IsLocalRing.residue A (φA g) = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hφA']
    have h1 : IsUnit (f.codRestrict A.toSubring hA (algebraMap _ _ g)) ↔
        IsUnit (algebraMap _ (Localization.AtPrime q) g) := ⟨fun h => hloc.1 _ h, fun h => h.map _⟩
    refine (not_congr h1).trans ?_
    rw [IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q) q g]
    exact not_not
  let τ : q.ResidueField →+* IsLocalRing.ResidueField A := Ideal.ResidueField.lift q θ
    (fun g hg => (hθ g).2 hg) fun g hg => IsUnit.mk0 _ fun h => hg ((hθ g).1 h)
  let σ : q.ResidueField →+* L := Ideal.ResidueField.lift q ψ le_rfl fun g hg => IsUnit.mk0 _ hg
  have hch : ∀ k', ∃ x₀ : J' k', y' ⟨k', x₀⟩ ≠ 0 ∧ (∀ x, y' ⟨k', x⟩ / y' ⟨k', x₀⟩ ∈ A) ∧
      ∀ k, bk k = k' → y' ⟨k', x₀⟩ = z ⟨k, c k⟩ := by
    intro k'
    by_cases hk : k' ∈ Set.range bk
    · obtain ⟨k, rfl⟩ := hk
      refine ⟨bx k (c k), hzc k, fun x => ?_, fun k₁ h => ?_⟩
      · have := hφA (X ⟨k, (bx k).symm x⟩)
        simpa [φ, ratioPt, hz] using this
      · obtain rfl := hbk h
        rfl
    · obtain ⟨x₀, h1, h2⟩ := exists_val A (fun x => y' ⟨k', x⟩) (hy' k')
      exact ⟨x₀, h1, h2, fun k h => absurd ⟨k, h⟩ hk⟩
  choose c' hc'0 hc'A hc'z using hch
  let u : (Σ k, J' k) → A := fun p => ⟨ratioPt y' c' p, hc'A p.1 p.2⟩
  let ub : (Σ k, J' k) → IsLocalRing.ResidueField A := fun p => IsLocalRing.residue A (u p)
  let E : MvPolynomial (Σ k, J' k) q.ResidueField →+* IsLocalRing.ResidueField A := eval₂Hom τ ub
  obtain ⟨m, hm, hEm⟩ := Ideal.exists_le_maximal (RingHom.ker E) (RingHom.ker_ne_top E)
  let _ : Field (MvPolynomial (Σ k, J' k) q.ResidueField ⧸ m) := Ideal.Quotient.field m
  refine ⟨q.ResidueField, MvPolynomial (Σ k, J' k) q.ResidueField ⧸ m, inferInstance, inferInstance, σ, inferInstance,
    finite_of_finite_type_of_isJacobsonRing _ _, fun p => algebraMap _ _ (X p : MRing J),
    fun p => Ideal.Quotient.mk m (X p), fun p => ?_, fun p => ?_, fun k => ⟨c' k, ?_⟩, ?_⟩
  · exact (Ideal.ResidueField.lift_algebraMap q ψ _ _ (X p)).trans (aeval_X _ _)
  · change Ideal.Quotient.mk m _ = Ideal.Quotient.mk m (C _)
    rw [Ideal.Quotient.eq]
    refine hEm ?_
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    simp only [E, coe_eval₂Hom, eval₂_X, eval₂_C]
    refine Eq.trans ?_ (Ideal.ResidueField.lift_algebraMap q θ _ _ (X p)).symm
    change IsLocalRing.residue A _ = IsLocalRing.residue A _
    congr 1
    apply Subtype.ext
    change y' _ / y' ⟨bk p.1, c' (bk p.1)⟩ = φ (X p)
    rw [hc'z _ p.1 rfl]
    simp [φ, ratioPt, hz]
  · have h1 : Ideal.Quotient.mk m (X ⟨k, c' k⟩) = Ideal.Quotient.mk m 1 := by
      rw [Ideal.Quotient.eq]
      refine hEm ?_
      rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_one]
      simp only [E, coe_eval₂Hom, eval₂_X]
      have : u ⟨k, c' k⟩ = 1 := Subtype.ext (div_self (hc'0 k))
      simp only [ub, this, map_one]
    intro h0
    exact one_ne_zero ((map_one _).symm.trans (h1.symm.trans h0))
  · refine le_mCoordIdeal (isMultiHomogIdeal y') fun g hg => ?_
    rw [mCoordIdeal_ratioPt y' c' hc'0] at hg
    have h1 : aeval u g = 0 := by
      apply Subtype.ext
      exact (aeval_hom A.subtype u g).trans (aeval_zero_of_mem hg)
    have h3 : IsLocalRing.residue A (aeval u g) = 0 := by rw [h1, map_zero]
    have h4 := hom_eq_aeval (E.comp (MvPolynomial.map (Int.castRingHom q.ResidueField))) ub
      (fun p => by simp only [RingHom.comp_apply, map_X, E, coe_eval₂Hom, eval₂_X]) g
    have h2 : E (MvPolynomial.map (Int.castRingHom q.ResidueField) g) = 0 :=
      h4.trans ((aeval_hom (IsLocalRing.residue A) u g).symm.trans h3)
    have h5 := hom_eq_aeval ((Ideal.Quotient.mk m).comp (MvPolynomial.map (Int.castRingHom q.ResidueField)))
      (fun p => Ideal.Quotient.mk m (X p)) (fun p => by simp only [RingHom.comp_apply, map_X]) g
    exact h5.symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (hEm h2))
end LevelTowerAlt
