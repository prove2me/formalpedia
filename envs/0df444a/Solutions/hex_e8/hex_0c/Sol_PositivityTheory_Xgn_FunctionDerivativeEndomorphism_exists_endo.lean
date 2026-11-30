-- Prove2me | solution 1 for PositivityTheory.Xgn.FunctionDerivativeEndomorphism.exists_endo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:32:08.917606+00:00
-- url     : https://prove2.me/submissions/5b7d9af5-40c2-4cf1-b96e-213b12dc3c3c

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_eb.hex_4b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAtOneCompOfIsDiffOf
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FunctionDerivativeEndomorphism
namespace PositivityTheory.Xgn.FunctionDerivativeEndomorphism
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] (Γ : QFGroup R T) {S : Scheme.{0}}
    (G : Over S) [GrpObj G] (x : Spec (CommRingCat.of R) ⟶ S) (i : Γ.G.left ⟶ G.left) (N : ℕ)
    (h : Γ.IsTorsionAlong G x N i) (a : G ⟶ G) [IsMonHom a] :
    ∃ b : Γ.G ⟶ Γ.G, b.left ≫ i = i ≫ a.left := by
  let g₀ : Over.mk (Γ.G.hom ≫ x) ⟶ G := Over.homMk i h.isOver
  have h0 : g₀ ^ N = 1 := (h.kernel Γ.G g₀).2 ⟨𝟙 _, by simp [g₀]⟩
  have h1 : (g₀ ≫ a) ^ N = 1 := by
    rw [← MonObj.pow_comp, h0, MonObj.one_comp]
  obtain ⟨b, hb⟩ := (h.kernel Γ.G (g₀ ≫ a)).1 h1
  exact ⟨b, hb⟩
end PositivityTheory.Xgn.FunctionDerivativeEndomorphism
