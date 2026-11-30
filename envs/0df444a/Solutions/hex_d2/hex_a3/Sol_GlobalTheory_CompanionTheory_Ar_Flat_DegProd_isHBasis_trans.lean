-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegProd.isHBasis_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:46:44.501215+00:00
-- url     : https://prove2.me/submissions/0a896868-45a5-4c97-a510-28e4ebbc8901

import Mathlib
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Definitions.hex_4e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExistStatement
import Definitions.hex_a6.hex_06.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FamilyHodgeLatticeDataStatement
import Definitions.hex_b9.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenSecondStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_df.hex_06.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuations
import Definitions.hex_75.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundles
import Definitions.hex_a0.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationBoundedFrame
import Theorems.hex_ec.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegProd_rhoH_trans
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_5e.hex_57.Thm_GlobalTheory_T_formal_isomorphism_transport
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
private theorem exists_injective_linearMap_eq_vmap {Ω : Type} [Field Ω] (A : ValuationSubring Ω) (n : ℕ) :
    ∃ L : ((Fin n → A) × (Fin n → A)) →ₗ[A] ((Fin n → Ω) × (Fin n → Ω)),
      Function.Injective L ∧ ∀ u, L u = vmap A.subtype u := by
  refine ⟨⟨⟨vmap A.subtype, ?_⟩, ?_⟩, ?_, fun u => rfl⟩
  · intro u u'
    exact Prod.ext (funext fun k => by delta GlobalTheory.CompanionTheory.Ar.Flat.DegZ.vmap; simp)
      (funext fun k => by delta GlobalTheory.CompanionTheory.Ar.Flat.DegZ.vmap; simp)
  · intro s u
    exact Prod.ext (funext fun k => by delta GlobalTheory.CompanionTheory.Ar.Flat.DegZ.vmap; simp [Algebra.smul_def])
      (funext fun k => by delta GlobalTheory.CompanionTheory.Ar.Flat.DegZ.vmap; simp [Algebra.smul_def])
  intro u u' h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · exact Subtype.ext (congrFun h1 k)
  · exact Subtype.ext (congrFun h2 k)
private theorem vmap_basis_linearIndependent_and_span {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {n : ℕ} {Ix : Type}
    [Fintype Ix] {v : Ix → (Fin n → A) × (Fin n → A)} (hli : LinearIndependent A v)
    (hsp : Submodule.span A (Set.range v) = ⊤) :
    LinearIndependent Ω (fun q => vmap A.subtype (v q)) ∧
      Submodule.span Ω (Set.range fun q => vmap A.subtype (v q)) = ⊤ := by
  classical
  obtain ⟨L, hLi, hL⟩ := exists_injective_linearMap_eq_vmap A n
  have hA : LinearIndependent A (L ∘ v) := hli.map' L (LinearMap.ker_eq_bot.2 hLi)
  have hK : LinearIndependent Ω (fun q => vmap A.subtype (v q)) := by
    have := (LinearIndependent.iff_fractionRing A Ω).1 hA
    simpa [Function.comp_def, hL] using this
  refine ⟨hK, Submodule.eq_top_of_finrank_eq ?_⟩
  rw [finrank_span_eq_card hK, ← Module.finrank_eq_card_basis (Basis.mk hli hsp.ge)]
  simp [Module.finrank_prod, Module.finrank_fin_fun]
end Place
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
variable {E : Type} [Field E] [NumberField E] [StarRing (𝓞 E)] {K : Type} [Field K] {C : ACurve K}
  {p d r : ℕ} (F : Family C p d (𝓞 E)) (i : C.I)
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegProd
theorem _root_.solution
    {x : Fin r → (Fin d → (C.v i).valuationSubring) × (Fin d → (C.v i).valuationSubring)}
    (hx : IsHBasis (F.Bi i) x) :
    IsHBasis F.B fun j => transH (F.φ i) (F.ψ i) (F.lam i) (vmap (C.v i).valuationSubring.subtype (x j)) := by
  obtain ⟨-, -, hbij, -⟩ := GlobalTheory.T.formal_isomorphism_transport _ _ _ _ _ _ _ _ (F.iso i)
  delta GlobalTheory.CompanionTheory.Ar.Flat.DegZ.IsHBasis at hx ⊢
  obtain ⟨hli, hsp⟩ := vmap_basis_linearIndependent_and_span (C.v i).valuationSubring hx.1 hx.2
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, ← rhoH_trans F i] using
      hli.map' (transH (F.φ i) (F.ψ i) (F.lam i)) (LinearMap.ker_eq_bot.2 hbij.1)
  · have key : Submodule.span K (Set.range (transH (F.φ i) (F.ψ i) (F.lam i) ∘
        fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) =>
          vmap (C.v i).valuationSubring.subtype
            (rhoH (F.Bi i) (RingOfIntegers.basis E q.2) (x q.1)))) = ⊤ := by
      rw [Set.range_comp, Submodule.span_image, hsp, Submodule.map_top,
        LinearMap.range_eq_top.2 hbij.2]
    simpa only [Function.comp_def, ← rhoH_trans F i] using key
end GlobalTheory.CompanionTheory.Ar.Flat.DegProd
