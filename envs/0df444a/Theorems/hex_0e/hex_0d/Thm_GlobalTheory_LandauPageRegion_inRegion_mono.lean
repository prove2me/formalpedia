-- Prove2me | Theorems.hex_0e.hex_0d.Thm_GlobalTheory_LandauPageRegion_inRegion_mono
-- name    : GlobalTheory.LandauPageRegion.inRegion_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:42:56.102893+00:00
-- url     : https://prove2.me/theorems/0e0df513-93d2-452d-a386-f8dba073b548
-- title:
--   Landau Page Region: in Region mono
-- statement:
--   The Landau Page Region construction uses the in Region mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/InRegionMono.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/InRegionMono.lean#L11-L21

import Mathlib
import Definitions.hex_d9.hex_06.Def_Formalism_LandauZeroFreeBounds_Statement
import Definitions.hex_ed.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LFunctionConjEqZero
import Definitions.hex_e0.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrderNeTop
import Definitions.hex_0b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZeroFreePrincipal
import Definitions.hex_9a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InRegionMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter
open GlobalTheory GlobalTheory.LandauPageRegion

theorem GlobalTheory.LandauPageRegion.inRegion_mono {c c' : ℝ} (h : c ≤ c') (q : ℕ) [NeZero q] {s : ℂ}
    (hs : Formalism.ZeroFreeDirichlet.InRegion c q s) : 1 - c' / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re := by sorry
