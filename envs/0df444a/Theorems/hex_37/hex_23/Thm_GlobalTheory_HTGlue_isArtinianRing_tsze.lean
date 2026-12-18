-- Prove2me | Theorems.hex_37.hex_23.Thm_GlobalTheory_HTGlue_isArtinianRing_tsze
-- name    : GlobalTheory.HTGlue.isArtinianRing_tsze
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:34:20.673954+00:00
-- url     : https://prove2.me/theorems/372304cb-2209-5edc-993d-bab03a2cf1e1
-- title:
--   HTGlue: is Artinian Ring tsze
-- statement:
--   The HTGlue construction uses the is Artinian Ring tsze property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArtinianRingTsze.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArtinianRingTsze.lean#L21-L22

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumProjSingle
import Definitions.hex_37.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBCTrivSqZeroExt
import Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingTsze
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section
open GlobalTheory GlobalTheory.HTGlue
variable {k : Type} [Field k] {d : ℕ}

theorem GlobalTheory.HTGlue.isArtinianRing_tsze (k : Type) [Field k] (d : ℕ) : IsArtinianRing (TrivSqZeroExt k (Fin d → k)) := by sorry
