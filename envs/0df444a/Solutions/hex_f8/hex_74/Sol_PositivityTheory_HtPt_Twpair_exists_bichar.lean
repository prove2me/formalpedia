-- Prove2me | solution 1 for PositivityTheory.HtPt.Twpair.exists_bichar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:45:32.025679+00:00
-- url     : https://prove2.me/submissions/c8dd206a-623e-4e71-9a43-f02c663dc94f

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Definitions.hex_f2.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairAlg
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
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
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpair
variable {La : Type} [AddCommGroup La]
namespace PositivityTheory.HtPt.Twpair
theorem _root_.solution {O : Type} [CommRing O] (p n : ℕ) (B : La →ₗ[ℤ] La →ₗ[ℤ] ℤ) (ζ : Oˣ) (hζ : ζ ^ p ^ n = 1) :
    ∃ β : LevGrp La p n →* LevGrp La p n →* Oˣ, ∀ a b, β (lev p n a) (lev p n b) = ζ ^ B a b := by
  let N := LinearMap.range ((p ^ n) • (LinearMap.id : La →ₗ[ℤ] La))
  let z : ℤ →ₗ[ℤ] Additive Oˣ := LinearMap.toSpanSingleton ℤ _ (Additive.ofMul ζ)
  have hz : ∀ k : ℤ, z ((p ^ n) • k) = 0 := by
    intro k
    rw [map_nsmul, LinearMap.toSpanSingleton_apply, smul_comm, ← ofMul_pow, hζ]
    simp
  let B' : La →ₗ[ℤ] La →ₗ[ℤ] Additive Oˣ := B.compr₂ z
  let B'' : (La ⧸ N) →ₗ[ℤ] (La ⧸ N) →ₗ[ℤ] Additive Oˣ := B'.liftQ₂ N N
    (by
      rintro _ ⟨a, rfl⟩
      rw [LinearMap.mem_ker]
      ext b
      simp only [B', LinearMap.smul_apply, LinearMap.id_apply, LinearMap.compr₂_apply, map_nsmul,
        LinearMap.zero_apply]
      rw [← map_nsmul, hz])
    (by
      rintro _ ⟨a, rfl⟩
      rw [LinearMap.mem_ker]
      ext b
      simp only [B', LinearMap.smul_apply, LinearMap.id_apply, LinearMap.compr₂_apply, map_nsmul,
        LinearMap.zero_apply, LinearMap.flip_apply]
      rw [← map_nsmul, hz])
  refine ⟨{ toFun := fun x => { toFun := fun y => (B'' x.toAdd y.toAdd).toMul
                                map_one' := by simp
                                map_mul' := by simp }
            map_one' := by ext; simp
            map_mul' := by intros; ext; simp }, fun a b => ?_⟩
  change (z (B a b)).toMul = _
  rw [LinearMap.toSpanSingleton_apply, ← ofMul_zpow]
  rfl
end PositivityTheory.HtPt.Twpair
