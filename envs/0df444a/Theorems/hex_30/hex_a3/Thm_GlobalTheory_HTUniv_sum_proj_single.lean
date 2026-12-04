-- Prove2me | Theorems.hex_30.hex_a3.Thm_GlobalTheory_HTUniv_sum_proj_single
-- name    : GlobalTheory.HTUniv.sum_proj_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:59.13214+00:00
-- url     : https://prove2.me/theorems/30a34faf-044a-5561-82a8-47cc2d09bec3
-- title:
--   HTUniv: sum proj single
-- statement:
--   The HTUniv construction uses the sum proj single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumProjSingle.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumProjSingle.lean#L62-L67

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumProjSingle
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
open GlobalTheory GlobalTheory.HTUniv

theorem GlobalTheory.HTUniv.sum_proj_single {k : Type} [Field k] {d : ℕ} (c₀ : Fin d → k) (j : Fin d) :
    (∑ i, c₀ i • LinearMap.proj (R := k) (φ := fun _ : Fin d => k) i) (Pi.single j 1) = c₀ j := by sorry
