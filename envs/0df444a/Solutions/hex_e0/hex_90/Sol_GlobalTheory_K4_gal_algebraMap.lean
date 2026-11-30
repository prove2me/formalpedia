-- Prove2me | solution 1 for GlobalTheory.K4.gal_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:16:45.175869+00:00
-- url     : https://prove2.me/submissions/bde75f74-81cf-452c-9178-4214eecd1ef1

import Mathlib
import Definitions.hex_57.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Mdl
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Theorems.hex_7b.hex_cd.Thm_GlobalTheory_K4_exp_injective
import Theorems.hex_f4.hex_7a.Thm_GlobalTheory_K4_exp_algebraMap_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Polynomial
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.K4
theorem _root_.solution (X : Tower Ω ε) (s : Ω ≃ₐ[ℚ] Ω) (c : Ω) :
    X.gal s (algebraMap Ω X.K c) = algebraMap Ω X.K (s c) := by
  apply exp_injective X
  ext r
  rw [X.gal_exp, exp_algebraMap_coeff, exp_algebraMap_coeff]
  split_ifs <;> simp
end GlobalTheory.K4
