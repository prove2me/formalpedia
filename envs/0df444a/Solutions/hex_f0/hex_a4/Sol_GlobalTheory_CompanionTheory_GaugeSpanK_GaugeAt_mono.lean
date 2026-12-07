-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GaugeSpanK.GaugeAt.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:38.849327+00:00
-- url     : https://prove2.me/submissions/52b2a8e6-0269-4d4f-9344-f93e8835fbe4

import Mathlib
import Definitions.hex_85.hex_7a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteGlobalStability_GenStable
import Definitions.hex_66.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaugeSmul
import Theorems.hex_4b.hex_a7.Thm_GlobalTheory_CompanionTheory_GaugeSpanK_module_le
import Theorems.hex_b6.hex_9f.Thm_GlobalTheory_CompanionTheory_GaugeSpanK_real_step
import Theorems.hex_fb.hex_04.Thm_GlobalTheory_CompanionTheory_GaugeSpanK_module_mul_le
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
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaugeSpanK
open Ad3 Ad3.K Ad3.K.GPK
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.GaugeSpanK
namespace GaugeAt
theorem _root_.solution {W : G3K K → ℂ} {Ω Ω' : Set (FiniteAdeleRing (𝓞 K) K)} {T T' : ℕ}
    (h : GaugeAt W Ω T) (hΩ : IsCompact Ω) (hs : Ω ⊆ Ω') (hT : T ≤ T') : GaugeAt W Ω' T' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hT
  obtain ⟨B, hB, hmod⟩ := module_le Ω hΩ
  intro N
  obtain ⟨C, hC⟩ := h (N + (∑ w : InfinitePlace K, w.mult) * d)
  refine ⟨max C 0 * (B * B) ^ d, fun a b k hk w => ?_⟩
  obtain ⟨u, hu⟩ := Finite.exists_max
    fun w' : InfinitePlace K => (1 + ‖(a : 𝔸[K]).1 w'‖) * (1 + ‖(b : 𝔸[K]).1 w'‖)
  obtain ⟨h1, h2⟩ := hC a b k hk u
  have hA : 0 < (IdeleGroup.ideleModule K a : ℝ) * IdeleGroup.ideleModule K b :=
    mul_pos (IdeleGroup.ideleModule K a).2 (IdeleGroup.ideleModule K b).2
  have hPw : 0 < (1 + ‖(a : 𝔸[K]).1 w‖) * (1 + ‖(b : 𝔸[K]).1 w‖) := by positivity
  have hP : 0 < (1 + ‖(a : 𝔸[K]).1 u‖) * (1 + ‖(b : 𝔸[K]).1 u‖) := by positivity
  refine ⟨?_, fun hne => ⟨hs (h2 hne).1, hs (h2 hne).2⟩⟩
  by_cases h0 : W (dg (a * b) b 1 * k) = 0
  · rw [h0, norm_zero]
    have : 0 ≤ max C 0 := le_max_right _ _
    positivity
  · obtain ⟨ha, hb⟩ := h2 h0
    have hle := module_mul_le hB a b u hu (hmod a ha) (hmod b hb)
    have hstep := real_step (max C 0) _ _ (B * B) T d _ N hA hP (le_max_right _ _) (by positivity) hle
    have hnum : 0 ≤ max C 0 * (B * B) ^ d /
        ((IdeleGroup.ideleModule K a : ℝ) * IdeleGroup.ideleModule K b) ^ (T + d) := by
      have : 0 ≤ max C 0 := le_max_right _ _
      positivity
    refine h1.trans (le_trans ?_ (hstep.trans ?_))
    · gcongr
      exact le_max_left _ _
    · exact div_le_div_of_nonneg_left hnum (by positivity) (pow_le_pow_left₀ hPw.le (hu w) N)
end GaugeAt
end GlobalTheory.CompanionTheory.GaugeSpanK
