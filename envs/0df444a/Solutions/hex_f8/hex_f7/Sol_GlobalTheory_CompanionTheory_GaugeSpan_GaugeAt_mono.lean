-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GaugeSpan.GaugeAt.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:28:02.416804+00:00
-- url     : https://prove2.me/submissions/8abd83cf-52c4-40ac-a872-cda2ce3c380f

import Mathlib
import Definitions.hex_c2.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GenStable
import Definitions.hex_d3.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteMulSupportBnd
import Theorems.hex_4f.hex_57.Thm_GlobalTheory_CompanionTheory_GaugeSpan_module_le
import Theorems.hex_9b.hex_16.Thm_GlobalTheory_CompanionTheory_GaugeSpan_real_step
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaugeSpan
open Ad3 Ad3.GP
namespace GlobalTheory.CompanionTheory.GaugeSpan
namespace GaugeAt
theorem _root_.solution {W : G3 → ℂ} {Ω Ω' : Set (FiniteAdeleRing (𝓞 ℚ) ℚ)} {T T' : ℕ}
    (h : GaugeAt W Ω T) (hΩ : IsCompact Ω) (hs : Ω ⊆ Ω') (hT : T ≤ T') : GaugeAt W Ω' T' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hT
  obtain ⟨B, hB, hmod⟩ := module_le Ω hΩ
  intro N
  obtain ⟨C, hC⟩ := h (N + d)
  refine ⟨max C 0 * (B * B) ^ d, fun a b k hk w => ?_⟩
  obtain ⟨h1, h2⟩ := hC a b k hk w
  have hA : 0 < (IdeleGroup.ideleModule ℚ a : ℝ) * IdeleGroup.ideleModule ℚ b :=
    mul_pos (IdeleGroup.ideleModule ℚ a).2 (IdeleGroup.ideleModule ℚ b).2
  have ha0 : 0 ≤ ‖(a : 𝔸[ℚ]).1 w‖ := norm_nonneg _
  have hb0 : 0 ≤ ‖(b : 𝔸[ℚ]).1 w‖ := norm_nonneg _
  have hP : 0 < (1 + ‖(a : 𝔸[ℚ]).1 w‖) * (1 + ‖(b : 𝔸[ℚ]).1 w‖) := by positivity
  refine ⟨?_, fun hne => ⟨hs (h2 hne).1, hs (h2 hne).2⟩⟩
  by_cases h0 : W (dg (a * b) b 1 * k) = 0
  · rw [h0, norm_zero]
    have : 0 ≤ max C 0 := le_max_right _ _
    positivity
  · obtain ⟨ha, hb⟩ := h2 h0
    have hma := hmod a ha w
    have hmb := hmod b hb w
    have hle : (IdeleGroup.ideleModule ℚ a : ℝ) * IdeleGroup.ideleModule ℚ b ≤
        B * B * ((1 + ‖(a : 𝔸[ℚ]).1 w‖) * (1 + ‖(b : 𝔸[ℚ]).1 w‖)) := by
      calc (IdeleGroup.ideleModule ℚ a : ℝ) * IdeleGroup.ideleModule ℚ b
          ≤ (B * (1 + ‖(a : 𝔸[ℚ]).1 w‖)) * (B * (1 + ‖(b : 𝔸[ℚ]).1 w‖)) :=
            mul_le_mul hma hmb (IdeleGroup.ideleModule ℚ b).2.le (by positivity)
        _ = _ := by ring
    refine h1.trans (le_trans ?_ (real_step (max C 0) _ _ (B * B) T d N hA hP (le_max_right _ _)
      (by positivity) hle))
    gcongr
    exact le_max_left _ _
end GaugeAt
end GlobalTheory.CompanionTheory.GaugeSpan
