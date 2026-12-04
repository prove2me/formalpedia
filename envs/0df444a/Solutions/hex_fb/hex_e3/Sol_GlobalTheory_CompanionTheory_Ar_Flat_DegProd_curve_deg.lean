-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegProd.curve_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:54:42.193668+00:00
-- url     : https://prove2.me/submissions/09827008-c6ce-4458-84a4-baf064010e9a

import Mathlib
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Definitions.hex_4e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExistStatement
import Definitions.hex_a6.hex_06.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FamilyHodgeLatticeDataStatement
import Definitions.hex_b9.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenSecondStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_df.hex_06.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuations
import Definitions.hex_75.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundles
import Definitions.hex_a0.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationBoundedFrame
import Theorems.hex_60.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegProd_exists_quot_basis
import Theorems.hex_20.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegProd_isLatOf_quot
import Theorems.hex_d2.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegProd_isHBasis_trans
import Theorems.hex_56.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegProd_mem_stdLat_iff
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_aa.hex_71.Thm_GlobalTheory_T_bundle_degree_eq_sum_valuations
import Theorems.hex_3d.hex_84.Thm_GlobalTheory_T_family_hodge_lattice_data
import Theorems.hex_e5.hex_f4.Thm_GlobalTheory_T_split_hermitian_generators_exist
import Theorems.hex_e7.hex_e4.Thm_GlobalTheory_T_sub_and_quotient_bundles
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_aa.hex_0c.Thm_ReciprocityTheory_PGsh_Lat_isUnit_det
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.DegZ
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegProd
open Module
section Alg
variable {O : Type} [CommRing O] {J : Type} [Fintype J] (b : Basis J ℤ O)
  {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
  (ρ : O →+* Module.End K V) (χ : O →+* K)
end Alg
section Place
variable {E : Type} [Field E] [NumberField E] [StarRing (𝓞 E)] {K : Type} [Field K] {C : ACurve K}
  {p d r : ℕ} (F : Family C p d (𝓞 E)) (i : C.I)
end Place
private theorem quot_deg_lemma_4 {K : Type} [Field K] (C : ACurve K) {V : Type} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {O : Type} [CommRing O] {J : Type} [Fintype J]
    (b : Basis J ℤ O) (ρ : O →+* Module.End K V) (χ : O →+* K) (H : C.I → AddSubgroup V)
    (hH : GlobalTheory.CompanionTheory.Ar.Crv.IsBun C H) (hχ : ∀ (i : C.I) (a : O), C.v i (χ a) ≤ 1) {r : ℕ}
    (x₀ : Fin r → V)
    (h₀li : LinearIndependent K fun q : Fin r × J => ρ (b q.2) (x₀ q.1))
    (h₀sp : Submodule.span K (Set.range fun q : Fin r × J => ρ (b q.2) (x₀ q.1)) = ⊤)
    (y : C.I → Fin r → V)
    (hyli : ∀ i, LinearIndependent K fun q : Fin r × J => ρ (b q.2) (y i q.1))
    (hysp : ∀ i, Submodule.span K (Set.range fun q : Fin r × J => ρ (b q.2) (y i q.1)) = ⊤)
    (hL : ∀ i z, z ∈ H i ↔ ∃ c : Fin r × J → K, (∀ q, C.v i (c q) ≤ 1) ∧
      z = ∑ q, c q • ρ (b q.2) (y i q.1))
    (N : C.I → Matrix (Fin r) (Fin r) K)
    (hN : ∀ i j, y i j - ∑ l, N i j l • x₀ l ∈ eigSpan ρ χ)
    (h0 : GlobalTheory.CompanionTheory.Ar.Crv.deg C (GlobalTheory.CompanionTheory.Ar.Crv.quot C H (eigSpan ρ χ)) = 0) :
    (∀ i, (N i).det ≠ 0) ∧ {i | C.v i (N i).det ≠ 1}.Finite ∧
      ∑ᶠ i, (C.w i : ℤ) * WithZero.log (C.v i (N i).det) = 0 := by
  classical
  obtain ⟨b₀, hb₀, -⟩ := exists_quot_basis b ρ χ x₀ h₀li h₀sp
  choose bq hbq1 hbq2 using fun i => exists_quot_basis b ρ χ (y i) (hyli i) (hysp i)
  have hLat : ∀ i, GlobalTheory.CompanionTheory.Ar.Crv.IsLatOf C i (bq i) (GlobalTheory.CompanionTheory.Ar.Crv.quot C H (eigSpan ρ χ) i) :=
    fun i => isLatOf_quot b ρ χ i (bq i) (H i) (hχ i) (hbq2 i) (hL i)
  have hBun := (GlobalTheory.T.sub_and_quotient_bundles K C V H (eigSpan ρ χ) hH).2
  obtain ⟨hfin, hdeg⟩ :=
    GlobalTheory.T.bundle_degree_eq_sum_valuations K C _ (GlobalTheory.CompanionTheory.Ar.Crv.quot C H (eigSpan ρ χ)) r b₀ bq hBun hLat
  have hdet : ∀ i, b₀.det (bq i) = (N i).det := by
    intro i
    have hbqN : ∀ j, bq i j = ∑ l, N i j l • b₀ l := by
      intro j
      rw [hbq1 i j]
      simp_rw [hb₀]
      rw [show (∑ l, N i j l • (eigSpan ρ χ).mkQ (x₀ l)) =
          (eigSpan ρ χ).mkQ (∑ l, N i j l • x₀ l) by rw [map_sum]; simp only [map_smul]]
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact hN i j
    have hM : b₀.toMatrix (bq i) = (N i).transpose := by
      ext a j
      rw [Basis.toMatrix_apply, hbqN, Matrix.transpose_apply, ← Basis.equivFun_symm_apply,
        ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [Basis.det_apply, hM, Matrix.det_transpose]
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [← hdet i]
    exact (b₀.isUnit_det (bq i)).ne_zero
  · simpa only [hdet] using hfin
  · rw [hdeg] at h0
    simpa only [hdet] using h0
end GlobalTheory.CompanionTheory.Ar.Flat.DegProd
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.DegZ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegProd
open Module
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegProd
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [StarRing (𝓞 E)] (K : Type) [Field K] (C : ACurve K) (p : ℕ) [Fact p.Prime] [CharP K p] (d r : ℕ) (F : Family C p d (𝓞 E)) (χ : 𝓞 E →+* K), (∀ a : 𝓞 E, ((Algebra.lmul ℤ (𝓞 E) a : Module.End ℤ (𝓞 E)).charpoly.map (Int.castRingHom K)).Splits) → (∀ (i : C.I) (a : 𝓞 E), C.v i (χ a) ≤ 1) → ∀ (x₀ : Fin r → (Fin d → K) × (Fin d → K)) (x : ∀ i : C.I, Fin r → (Fin d → (C.v i).valuationSubring) × (Fin d → (C.v i).valuationSubring)) (N : C.I → Matrix (Fin r) (Fin r) K), IsHBasis F.B x₀ → (∀ i, IsHBasis (F.Bi i) (x i)) → (∀ i j, transH (F.φ i) (F.ψ i) (F.lam i) (vmap (C.v i).valuationSubring.subtype (x i j)) - ∑ l, N i j l • x₀ l ∈ eigW F.B χ) → (∀ i, (N i).det ≠ 0) ∧ {i | C.v i (N i).det ≠ 1}.Finite ∧ ∑ᶠ i, (C.w i : ℤ) * WithZero.log (C.v i (N i).det) = 0 := by
  intro E _ _ _ K _ C p _ _ d r F χ hspl hχ x₀ x N hx₀ hx hN
  classical
  rcases isEmpty_or_nonempty C.I with hI | hI
  · refine ⟨fun i => (IsEmpty.false i).elim,
      Set.finite_empty.subset fun i _ => (IsEmpty.false i).elim, ?_⟩
    rw [finsum_of_isEmpty]
  obtain ⟨D, hDρ, hDH⟩ := GlobalTheory.T.family_hodge_lattice_data K C p d (𝓞 E) F hI
  have hW : eigW F.B χ = eigSpan D.ρH χ := by
    delta GlobalTheory.CompanionTheory.Ar.Flat.DegZ.eigW
    simp only [eigSpan, hDρ]
  obtain ⟨h₀li, h₀sp⟩ := hx₀
  have hHB := fun i => isHBasis_trans F i (hx i)
  have hL : ∀ i y, y ∈ D.H i ↔ ∃ c : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) → K,
      (∀ q, C.v i (c q) ≤ 1) ∧ y = ∑ q, c q • D.ρH (RingOfIntegers.basis E q.2)
        (transH (F.φ i) (F.ψ i) (F.lam i) (vmap (C.v i).valuationSubring.subtype (x i q.1))) := by
    intro i y
    rw [hDH i y, mem_stdLat_iff F i (hx i) y]
    simp only [hDρ]
  have hyli : ∀ i, LinearIndependent K fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) =>
      D.ρH (RingOfIntegers.basis E q.2)
        (transH (F.φ i) (F.ψ i) (F.lam i) (vmap (C.v i).valuationSubring.subtype (x i q.1))) := by
    intro i
    obtain ⟨h1, -⟩ := hHB i
    simpa only [hDρ] using h1
  have hysp : ∀ i, Submodule.span K (Set.range fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) =>
      D.ρH (RingOfIntegers.basis E q.2)
        (transH (F.φ i) (F.ψ i) (F.lam i) (vmap (C.v i).valuationSubring.subtype (x i q.1)))) = ⊤ := by
    intro i
    obtain ⟨-, h2⟩ := hHB i
    simpa only [hDρ] using h2
  have h0 := GlobalTheory.T.split_hermitian_generators_exist E K C p d r D χ hspl fun i =>
    ⟨fun j => transH (F.φ i) (F.ψ i) (F.lam i) (vmap (C.v i).valuationSubring.subtype (x i j)),
      hyli i, hL i⟩
  exact quot_deg_lemma_4 C (RingOfIntegers.basis E) D.ρH χ D.H D.H_bun hχ x₀
    (by simpa only [hDρ] using h₀li) (by simpa only [hDρ] using h₀sp)
    (fun i j => transH (F.φ i) (F.ψ i) (F.lam i) (vmap (C.v i).valuationSubring.subtype (x i j)))
    hyli hysp hL N (fun i j => by rw [← hW]; exact hN i j) h0
end GlobalTheory.CompanionTheory.Ar.Flat.DegProd
