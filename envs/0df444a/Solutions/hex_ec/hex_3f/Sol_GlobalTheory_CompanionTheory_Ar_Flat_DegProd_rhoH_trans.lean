-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegProd.rhoH_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:44:35.047682+00:00
-- url     : https://prove2.me/submissions/2c559657-e23c-432e-b798-bac0c5312f89

import Mathlib
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Definitions.hex_4e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExistStatement
import Definitions.hex_a6.hex_06.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FamilyHodgeLatticeDataStatement
import Definitions.hex_b9.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenSecondStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_df.hex_06.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuations
import Definitions.hex_75.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundles
import Definitions.hex_a0.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationBoundedFrame
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_5e.hex_57.Thm_GlobalTheory_T_formal_isomorphism_transport
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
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
private theorem rhoH_vmap_of_isMapOf {R R₂ : Type} [CommRing R] [CommRing R₂] {n : ℕ} {O : Type} [CommRing O]
    [StarRing O] (f : R →+* R₂) {B : Germ.FB R n O} {B₂ : Germ.FB R₂ n O} (h : IsMapOf f B B₂) (a : O)
    (u : (Fin n → R) × (Fin n → R)) : rhoH B₂ a (vmap f u) = vmap f (rhoH B a u) := by
  have hrho : ∀ a : O, rho B₂ a = (rho B a).map f := by
    intro a
    ext k l
    delta GlobalTheory.CompanionTheory.Ar.Conj.rho GlobalTheory.CompanionTheory.Ar.Conj.lin
    simp only [h.act, MvPowerSeries.coeff_map]
    rfl
  have hbil : bil (B₂.ad a) 1 1 = (bil (B.ad a) 1 1).map f := by
    ext k l
    delta GlobalTheory.CompanionTheory.Ar.Conj.bil
    simp only [h.ad, MvPowerSeries.coeff_map]
    rfl
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · delta GlobalTheory.CompanionTheory.Ar.Conj.rhoH GlobalTheory.CompanionTheory.Ar.Flat.DegZ.vmap
    simp [hrho, RingHom.map_mulVec, Matrix.toLin'_apply, Function.comp_def]
  · delta GlobalTheory.CompanionTheory.Ar.Conj.rhoH GlobalTheory.CompanionTheory.Ar.Flat.DegZ.vmap
    simp [hrho, hbil, RingHom.map_mulVec, Matrix.toLin'_apply, Matrix.transpose_map,
      Function.comp_def]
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
theorem _root_.solution (a : 𝓞 E)
    (u : (Fin d → (C.v i).valuationSubring) × (Fin d → (C.v i).valuationSubring)) :
    rhoH F.B a (transH (F.φ i) (F.ψ i) (F.lam i) (vmap (C.v i).valuationSubring.subtype u)) =
      transH (F.φ i) (F.ψ i) (F.lam i) (vmap (C.v i).valuationSubring.subtype (rhoH (F.Bi i) a u)) := by
  have h := (GlobalTheory.T.formal_isomorphism_transport _ _ _ _ _ _ _ _ (F.iso i)).2.2.2.2.1 a
  rw [← LinearMap.comp_apply, h, LinearMap.comp_apply, rhoH_vmap_of_isMapOf _ (F.mapK i)]
end GlobalTheory.CompanionTheory.Ar.Flat.DegProd
