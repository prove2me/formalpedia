-- Prove2me | Theorems.hex_37.hex_07.Thm_UpperTheory_GalN_V_WinC_map_mul
-- name    : UpperTheory.GalN.V.WinC.map_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:51.785049+00:00
-- url     : https://prove2.me/theorems/3707b42f-b2ff-4127-94af-584a4f4b1611
-- title:
--   Win C: map mul
-- statement:
--   The Win C construction uses the map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/SumThree.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/SumThree.lean#L12-L21

import Mathlib
import Definitions.hex_19.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SumThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V

theorem UpperTheory.GalN.V.WinC.map_mul {c s : ℝ} {B : Multiset ℂ} (h : WinC c s B) {u : ℂ} (hu : u ≠ 0) :
    WinC (‖u‖ * c) s (B.map (u * ·)) := by sorry
