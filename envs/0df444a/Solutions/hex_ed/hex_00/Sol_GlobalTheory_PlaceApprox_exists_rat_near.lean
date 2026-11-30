-- Prove2me | solution 1 for GlobalTheory.PlaceApprox.exists_rat_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:18:07.754721+00:00
-- url     : https://prove2.me/submissions/132e3ead-8b6e-412b-b664-fbe518b5c37a

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRatNear
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_39.hex_f1.Thm_GlobalTheory_PlaceComponents_exists_trace_norm
import Theorems.hex_42.hex_6c.Thm_GlobalTheory_PlaceComponents_homP_conjK
import Theorems.hex_90.hex_03.Thm_GlobalTheory_PlaceComponents_isIdem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.PlaceComponents GlobalTheory.QuadSubfield
open GlobalTheory GlobalTheory.PlaceApprox
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace GlobalTheory.PlaceApprox
theorem _root_.solution (h : ∀ m : ℕ, ∃ ε : 𝓞 D.host.K, IsIdem D lam m ε) (c : D.host.K) (η : ℝ) (hη : 0 < η) :
    ∃ t : ℚ, ‖homP D lam c - (t : ℂ_[p])‖ < η := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set S := ‖homP D lam c‖ + ‖homPbar D lam c‖ + 1 with hS
  have hS0 : 0 < S := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hη hS0) (inv_lt_one_of_one_lt₀ hp)
  obtain ⟨ε, hε⟩ := h m
  rw [isIdem_iff, zpow_neg, zpow_natCast, ← inv_pow] at hε
  obtain ⟨t, -, ht, -⟩ := exists_trace_norm D ((ε : D.host.K) * c)
  refine ⟨t, ?_⟩
  have h1 := congrArg (homP D lam) ht
  rw [map_add, homP_conjK, map_mul, map_mul, map_ratCast] at h1
  have h2 : homP D lam c - (t : ℂ_[p]) =
      -((homP D lam (ε : D.host.K) - 1) * homP D lam c + homPbar D lam (ε : D.host.K) * homPbar D lam c) := by
    rw [← h1]; ring
  rw [h2, norm_neg]
  rw [lt_div_iff₀ hS0] at hm
  have hq : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ m := by positivity
  calc _ ≤ ‖homP D lam (ε : D.host.K) - 1‖ * ‖homP D lam c‖ +
        ‖homPbar D lam (ε : D.host.K)‖ * ‖homPbar D lam c‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ (p : ℝ)⁻¹ ^ m * ‖homP D lam c‖ + (p : ℝ)⁻¹ ^ m * ‖homPbar D lam c‖ := by
        gcongr
        exacts [hε.1, hε.2]
    _ ≤ (p : ℝ)⁻¹ ^ m * S := by rw [hS]; nlinarith
    _ < η := hm
end GlobalTheory.PlaceApprox
