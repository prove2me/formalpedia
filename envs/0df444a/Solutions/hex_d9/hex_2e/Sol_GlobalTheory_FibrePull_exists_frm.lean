-- Prove2me | solution 1 for GlobalTheory.FibrePull.exists_frm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:59:37.465398+00:00
-- url     : https://prove2.me/submissions/ca396016-175f-4bf7-9c0b-4e81ca6696fc

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFptsPull
import Theorems.hex_3c.hex_f1.Thm_GlobalTheory_FibrePull_exists_chart_pt
import Theorems.hex_b3.hex_96.Thm_GlobalTheory_FibrePull_isUnit_wv
import Theorems.hex_36.hex_6f.Thm_GlobalTheory_FibrePull_wv_trans
import Theorems.hex_f2.hex_cd.Thm_GlobalTheory_FibrePull_valR_g_self
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.FibrePull
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {A : Type} [CommRing A] [IsLocalRing A]
namespace GlobalTheory.FibrePull
theorem _root_.solution {w : LB.Iso L' (L.pull F)} (hw : w.IsGen) (hL : L.IsLB) (hL' : L'.IsLB) (x : Sp A ⟶ X')
    (τ : L.ι → A) (hτ : IsFrm L (x ≫ F) τ) : ∃ τ' : L'.ι → A, IsFrm L' x τ' ∧
      ∀ j k, ⊤ ≤ (x ≫ F) ⁻¹ᵁ L.U j → ⊤ ≤ x ⁻¹ᵁ L'.U k → τ j = wv w x j k * τ' k := by
  obtain ⟨j₀, h₀⟩ := exists_chart_pt hL (x ≫ F)
  have key : ∀ k, ⊤ ≤ x ⁻¹ᵁ L'.U k → τ j₀ = wv w x j₀ k * (Ring.inverse (wv w x j₀ k) * τ j₀) := fun k hk => by
    rw [Ring.mul_inverse_cancel_left _ _ (isUnit_wv w x h₀ hk)]
  refine ⟨fun k => Ring.inverse (wv w x j₀ k) * τ j₀, ⟨fun k hk => ?_, fun k k' hkk => ?_⟩, fun j k hj hk => ?_⟩
  · exact (isUnit_ringInverse.2 (isUnit_wv w x h₀ hk)).mul (hτ.1 _ h₀)
  · have hk : ⊤ ≤ x ⁻¹ᵁ L'.U k := fun _ hz => (hkk hz).1
    have hk' : ⊤ ≤ x ⁻¹ᵁ L'.U k' := fun _ hz => (hkk hz).2
    refine (isUnit_wv w x h₀ hk).mul_left_cancel ?_
    rw [← key k hk, ← _root_.mul_assoc, wv_trans hw x h₀ h₀ hk hk', valR_g_self hL _ h₀, _root_.one_mul, ← key k' hk']
  · have e := wv_trans hw x hj h₀ hk hk
    rw [valR_g_self hL' _ hk, _root_.mul_one] at e
    rw [e, _root_.mul_assoc, ← key k hk]
    exact hτ.2 j j₀ (fun _ hz => ⟨hj hz, h₀ hz⟩)
end GlobalTheory.FibrePull
