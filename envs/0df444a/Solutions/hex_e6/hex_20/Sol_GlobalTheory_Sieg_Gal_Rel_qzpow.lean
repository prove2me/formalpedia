-- Prove2me | solution 1 for GlobalTheory.Sieg.Gal.Rel.qzpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:47:49.089854+00:00
-- url     : https://prove2.me/submissions/20e6f05d-2ab4-4cc0-8a35-a37424931986

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Definitions.hex_77.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasQExpansionModularForm
import Definitions.hex_28.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitCoeffGaloisLevel
import Theorems.hex_94.hex_b7.Thm_GlobalTheory_Sieg_Gal_q_ne
import Theorems.hex_91.hex_23.Thm_GlobalTheory_Sieg_Gal_Cj_qpow
import Theorems.hex_dc.hex_c9.Thm_GlobalTheory_Sieg_Gal_Cj_rel
import Theorems.hex_09.hex_b7.Thm_GlobalTheory_Sieg_Gal_Rel_zpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model GlobalTheory.Sieg.Hol PowerSeries
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Gal
local notation "𝕢" => Function.Periodic.qParam
variable {σ : ℂ ≃+* ℂ} {h : ℝ} {f f' g g' : ℍ → ℂ}
namespace GlobalTheory.Sieg.Gal
namespace Rel
theorem _root_.solution (hh : 0 < h) (j : ℤ) : Rel σ h (fun τ => 𝕢 h τ ^ j) fun τ => 𝕢 h τ ^ j :=
  Rel.zpow hh (by simpa using (Cj.qpow (σ := σ) (h := h) 1).rel) (q_ne h) (q_ne h) j
end Rel
end GlobalTheory.Sieg.Gal
