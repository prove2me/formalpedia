-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.H.unrQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:48:48.962896+00:00
-- url     : https://prove2.me/submissions/feef2ae7-6f63-45b7-96b4-db47523a8d4f

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_28.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Match
import Definitions.hex_88.hex_9a.Def_GroundTheory_LocalFields_UnramifiedDefs
import Definitions.hex_d7.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_UnrQ
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_19.hex_9f.Thm_GroundTheory_LocalField_isUnramified_iff_finrank_residueField
import Theorems.hex_98.hex_4a.Thm_GroundTheory_LocalField_map_maximalIdeal
import Theorems.hex_90.hex_fd.Thm_GroundTheory_LocalField_maximalIdeal_ne_bot
import Theorems.hex_7c.hex_99.Thm_GroundTheory_LocalField_ramificationIndex_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H
open ValuativeRel
namespace UpperTheory.ConvolutionTheory.H
theorem _root_.solution :
    ∀ (k E : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E], PositivityTheory.Rg.Tf.Loc.IsUnramifiedLoc k E →
      qF E = qF k ^ Module.finrank k E ∧
      ∀ ϖ : kˣ, PositivityTheory.Rg.Tf.Loc.IsUniformiser (ϖ : k) → PositivityTheory.Rg.Tf.Loc.IsUniformiser (algebraMap k E (ϖ : k)) := by
  intro k E _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨π, hπ1, hπ2⟩
  have hlt : ∀ a : k, valuation E (algebraMap k E a) < 1 ↔ valuation k a < 1 := fun a =>
    Valuation.HasExtension.val_map_lt_one_iff (valuation k) (valuation E) a
  have hπk : valuation k π < 1 := (hlt π).1 hπ1
  refine ⟨?_, fun ϖ ⟨h1, h2, h3⟩ => ⟨(hlt _).2 h1, (map_ne_zero _).2 h2, fun x hx => (hπ2 x hx).trans ?_⟩⟩
  · have hmem : ∀ {F : Type} [Field F] [ValuativeRel F] (x : 𝒪[F]),
        x ∈ IsLocalRing.maximalIdeal 𝒪[F] ↔ valuation F (x : F) < 1 := fun x =>
      Valuation.mem_maximalIdeal_iff _ _
    let p : 𝒪[k] := ⟨π, hπk.le⟩
    have hle : IsLocalRing.maximalIdeal 𝒪[E] ≤
        (IsLocalRing.maximalIdeal 𝒪[k]).map (algebraMap 𝒪[k] 𝒪[E]) := by
      intro x hx
      have hd : algebraMap 𝒪[k] 𝒪[E] p ∣ x :=
        (Valuation.integer.integers (valuation E)).le_iff_dvd.1 (hπ2 x ((hmem x).1 hx))
      obtain ⟨c, rfl⟩ := hd
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ((hmem p).2 hπk))
    rw [GroundTheory.LocalField.map_maximalIdeal] at hle
    have he : GroundTheory.LocalField.ramificationIndex k E = 1 := by
      have hpos := GroundTheory.LocalField.ramificationIndex_pos k E
      by_contra hne
      have h2 : 2 ≤ GroundTheory.LocalField.ramificationIndex k E := by omega
      have h3 := hle.trans (Ideal.pow_le_pow_right h2)
      have h4 := Ideal.pow_succ_lt_pow (GroundTheory.LocalField.maximalIdeal_ne_bot E) 1
      rw [pow_one] at h4
      exact not_le_of_gt h4 h3
    have hf := (GroundTheory.LocalField.isUnramified_iff_finrank_residueField k E).1 ⟨he⟩
    rw [← hf]
    exact Module.natCard_eq_pow_finrank (K := 𝓀[k]) (V := 𝓀[E])
  · exact (Valuation.HasExtension.val_map_le_iff (valuation k) (valuation E) _ _).2 (h3 π hπk)
end UpperTheory.ConvolutionTheory.H
