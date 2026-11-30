-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vGe_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:54:44.520147+00:00
-- url     : https://prove2.me/submissions/42db263b-710c-4624-b53c-2b2f04d9b6ee

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_6f.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_piK_ne
import Theorems.hex_08.hex_ce.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vsc_def
import Theorems.hex_a0.hex_2e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_iff
import Theorems.hex_a0.hex_07.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGe_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hfr : IsFractionRing X.G.O X.G.Kf) {j : ℕ} {a : X.G.Kf} {F : X.Fm j} {g h : ℝ}
    (ha : X.vGeK a g) (hF : X.vGe j F h) : X.vGe j (a • F) (g + h) := by
  obtain ⟨c, rfl⟩ := (vGeK_iff X).1 ha
  obtain ⟨F0, h0, rfl⟩ := (vGe_iff X).1 hF
  have hle : ⌈(g + h) * (X.eO : ℝ)⌉ ≤ ⌈g * (X.eO : ℝ)⌉ + ⌈h * (X.eO : ℝ)⌉ := by
    rw [Int.ceil_le]
    push_cast
    rw [add_mul]
    linarith [Int.le_ceil (g * (X.eO : ℝ)), Int.le_ceil (h * (X.eO : ℝ))]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
  refine (vGe_iff X).2 ⟨(X.vp ^ k * c) • F0, (X.Int j).smul_mem _ h0, ?_⟩
  have e : ⌈g * (X.eO : ℝ)⌉ + ⌈h * (X.eO : ℝ)⌉ = ⌈(g + h) * (X.eO : ℝ)⌉ + k := by omega
  have hz : piK X ^ ⌈g * (X.eO : ℝ)⌉ * piK X ^ ⌈h * (X.eO : ℝ)⌉ =
      piK X ^ ⌈(g + h) * (X.eO : ℝ)⌉ * algebraMap X.G.O X.G.Kf X.vp ^ k := by
    rw [← zpow_add₀ (piK_ne X hfr), e, zpow_add₀ (piK_ne X hfr), zpow_natCast]
  rw [← algebraMap_smul X.G.Kf (X.vp ^ k * c) F0, smul_smul, smul_smul]
  congr 1
  rw [vsc_def, vsc_def, vsc_def, map_mul, map_pow]
  linear_combination (-(algebraMap X.G.O X.G.Kf c)) * hz
end Formalism.MainNotions.FormalGroupSystem.Pf
