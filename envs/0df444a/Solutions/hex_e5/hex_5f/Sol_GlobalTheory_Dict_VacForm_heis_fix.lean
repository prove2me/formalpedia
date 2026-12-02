-- Prove2me | solution 1 for GlobalTheory.Dict.VacForm.heis_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:58:10.950984+00:00
-- url     : https://prove2.me/submissions/2cfe70d4-1086-4495-8264-612770a85a52

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_e5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaCharacteristicsIffTestFunctionThetaSeries
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EqOfSiegelThetaSeriesRationalEq
import Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticSiegelActionMemUpperHalfSpaceAndCocycl
import Definitions.hex_98.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsWeilOfSymplectic
import Definitions.hex_5a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergOperatorRationalPointLaws
import Definitions.hex_56.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CanonicalThetaExponentSymplecticInvariant
import Definitions.hex_f9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodCoordinateThetaOfSignedHeisenbergVacuum
import Theorems.hex_9a.hex_58.Thm_GlobalTheory_Dict_VacForm_can_heis
import Theorems.hex_ad.hex_9d.Thm_GlobalTheory_Dict_VacForm_eq_of_can_eq
import Theorems.hex_88.hex_d5.Thm_GlobalTheory_Dict_VacForm_can_smul
import Theorems.hex_95.hex_9a.Thm_GlobalTheory_SW_EF_crd
import Theorems.hex_f5.hex_0e.Thm_GlobalTheory_SW_UnAct_thA_smul
import Theorems.hex_8b.hex_fa.Thm_GlobalTheory_SW_crd_zero
import Theorems.hex_68.hex_da.Thm_GlobalTheory_SW_heisG_laws
import Theorems.hex_6b.hex_d1.Thm_GlobalTheory_SW_heisS_laws
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero


section
section Siegel
open Matrix Complex GlobalTheory GlobalTheory.SW
open scoped ComplexConjugate Real Classical
namespace GlobalTheory.Dict.VacForm
variable {n g : ℕ}
end GlobalTheory.Dict.VacForm
end Siegel
section Basis
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
namespace GlobalTheory.Dict.VacForm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
private theorem isSB_smul_rat_matrix {κ ι : Type} [Fintype κ] [Fintype ι] (c : ℂ)
    {φ : Matrix κ ι ℚ → ℂ} (h : IsSB φ) : IsSB (c • φ) := by
  obtain ⟨R, hR, h1, h2⟩ := h
  refine ⟨R, hR, fun x hx => h1 x fun h0 => hx (by simp [h0]), fun x y hy => ?_⟩
  simp only [Pi.smul_apply, h2 x y hy]
end GlobalTheory.Dict.VacForm
end Basis
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.Dict.VacForm
end GlobalTheory.Dict.VacForm
end

set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.VacForm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.Dict.VacForm
theorem _root_.solution (hs : IsSympl X bas) (hn : Even n) {w : E} {L : Lt E r} {v ψ : TF n g}
    (hv : IsVac X bas w (tens (stdL E n) L) v) (hψ : IsSB ψ) {x : Frame X.Ψ r} (hx : x ∈ X.dom)
    {h τ : Matrix (Fin g) (Fin g) ℂ} (hh : IsUnit h.det) (hτ : τ ∈ Siegel (Fin g))
    (e1 : can h τ ψ = thA X bas idx v x) (e2 : hf h τ = Dict.hx X bas idx x)
    {u : Fin r → E} (hu : u ∈ L) (k : Fin n) {a b : Matrix (Fin n) (Fin g) ℚ}
    (h0 : ∀ l, l ≠ k → a l = 0 ∧ b l = 0)
    (h1 : h *ᵥ pv X idx x u = qv (a k) + τ *ᵥ qv (b k)) :
    eps1 X w u • heisS a b ψ = ψ := by
  obtain ⟨hvSB, -, hvfix⟩ := hv
  have hmem : (Pi.single k 1 : Fin n → E) ∈ stdL E n := by
    simp [stdL]
    exact Submodule.subset_span ⟨k, rfl⟩
  have hy : vecMulVec (Pi.single k 1) u ∈ tens (stdL E n) L :=
    AddSubgroup.subset_closure ⟨Pi.single k 1, hmem, u, hu, rfl⟩
  have hyk : vecMulVec (Pi.single k (1 : E)) u k = u := by
    funext j; simp [vecMulVec]
  have hyl : ∀ l, l ≠ k → vecMulVec (Pi.single k (1 : E)) u l = 0 := by
    intro l hl; funext j; simp [vecMulVec, Pi.single_apply, hl]
  have per0 : per X x 0 = 0 := by
    funext p
    have he : Data.emb (p.1 : E →+* ℂ) (0 : Fin r → E) = 0 :=
      funext fun a => map_zero (p.1 : E →+* ℂ)
    simp [per, hermC, he]
  have pv0 : pv X idx x 0 = 0 := by
    simp only [Dict.pv, per0]; rfl
  have EF00 : EF X 0 (w • 0) = 0 := by
    rw [smul_zero, EF_crd hs, crd_zero hs]; simp
  have heps : epsW X w (vecMulVec (Pi.single k 1) u) = eps1 X w u := by
    simp only [epsW, Dict.eps1]
    rw [Finset.sum_eq_single k (fun l _ hl => by rw [hyl l hl, EF00])
      (fun h' => absurd (Finset.mem_univ k) h'), hyk]
  have qv0 : qv (0 : Fin g → ℚ) = 0 := by funext i; simp [qv]
  have hq : ∀ l, h *ᵥ pv X idx x (vecMulVec (Pi.single k 1) u l) = qv (a l) + τ *ᵥ qv (b l) := by
    intro l
    by_cases hl : l = k
    · subst hl; rw [hyk]; exact h1
    · rw [hyl l hl, (h0 l hl).1, (h0 l hl).2, pv0, qv0]; simp
  have hSB : IsSB (eps1 X w u • heisS a b ψ) :=
    isSB_smul_rat_matrix _ (heisS_laws (Fin n) (Fin g) a b ψ hψ).1
  apply eq_of_can_eq hτ hh hSB hψ
  funext z
  obtain ⟨-, -, -, hG⟩ := heisG_laws E r X g bas idx n hs hn
  obtain ⟨-, -, -, -, hthA⟩ := hG (vecMulVec (Pi.single k 1) u) v hvSB
  rw [can_smul, can_heis hτ hψ a b _ hq z, e1, e2]
  conv_rhs => rw [← hvfix _ hy]
  rw [UnAct.thA_smul, Pi.smul_apply, smul_eq_mul, hthA x hx z, heps]
  rfl
end GlobalTheory.Dict.VacForm
