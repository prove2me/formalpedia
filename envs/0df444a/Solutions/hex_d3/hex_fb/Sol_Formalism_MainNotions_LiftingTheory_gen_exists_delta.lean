-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.gen_exists_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:24:16.763972+00:00
-- url     : https://prove2.me/submissions/489fe237-3a0b-4875-8076-8804b0231db8

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_ad.hex_4c.Thm_Formalism_MainNotions_LiftingTheory_gen_red_one_iff
import Theorems.hex_3b.hex_53.Thm_Formalism_MainNotions_LiftingTheory_gen_tors_one
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (hl : l ≠ 2) {Γ : Type} [CommGroup Γ] (ψ : Γ →* ℤ_[l]ˣ)
    (hψ : Function.Injective ψ) (S : Finset Γ) (hS : ∀ g, g ∈ S ↔ ∃ k : ℕ, 0 < k ∧ g ^ k = 1)
    (hcard : S.card = l - 1) :
    ∃ δ ∈ S, ∀ x : (ZMod l)ˣ, x ∈ Subgroup.zpowers (genRed l (ψ δ)) := by
  classical
  let f : Γ →* (ZMod l)ˣ := (genRed l).comp ψ
  have hinj : Set.InjOn f (S : Set Γ) := by
    intro a ha b hb hab
    obtain ⟨ka, hka, hka'⟩ := (hS a).1 ha
    obtain ⟨kb, hkb, hkb'⟩ := (hS b).1 hb
    have h1 : f (a * b⁻¹) = 1 := by rw [map_mul, map_inv, hab, mul_inv_cancel]
    have h2 : (a * b⁻¹) ^ (ka * kb) = 1 := by
      rw [mul_pow, inv_pow, pow_mul, hka', one_pow, mul_comm ka kb, pow_mul, hkb', one_pow,
        inv_one, mul_one]
    have h3 : ψ (a * b⁻¹) = 1 := by
      apply gen_tors_one hl _ (ka * kb) (Nat.mul_pos hka hkb)
      · rw [← map_pow, h2, map_one]
      · exact (gen_red_one_iff _).1 h1
    have h4 : a * b⁻¹ = 1 := hψ (by rw [h3, map_one])
    exact mul_inv_eq_one.1 h4
  have himg : S.image f = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hcard, ZMod.card_units]
  obtain ⟨gb, hgb⟩ := IsCyclic.exists_generator (α := (ZMod l)ˣ)
  obtain ⟨δ, hδ, hδf⟩ := Finset.mem_image.1 (himg ▸ Finset.mem_univ gb)
  refine ⟨δ, hδ, fun x => ?_⟩
  have : genRed l (ψ δ) = gb := hδf
  rw [this]
  exact hgb x
end Formalism.MainNotions.LiftingTheory
