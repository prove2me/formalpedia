-- Prove2me | Theorems.hex_2d.hex_e6.Thm_P2M_GlobalTheory_Strata___comp___fe59630e6dc8
-- name    : P2M_GlobalTheory_Strata___comp___fe59630e6dc8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:55:13.195988+00:00
-- url     : https://prove2.me/theorems/2de606bd-aaee-5160-8f50-ef5acd1e878c
-- title:
--   P2 M Global Theory Strata   comp   fe59630e6dc8: P2 M Global Theory Strata   comp   fe59630e6dc8
-- statement:
--   The P2 M Global Theory Strata   comp   fe59630e6dc8 construction uses the P2 M Global Theory Strata   comp   fe59630e6dc8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ReductionUniformizerPoint.lean#L117-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ReductionUniformizerPoint.lean#L117-L121

import Mathlib
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Strata
variable {X : Scheme.{0}} {ι : Type} (I : ι → X.IdealSheafData)
variable [LinearOrder ι]

theorem P2M_GlobalTheory_Strata___comp___fe59630e6dc8 {s : ℕ} {i j : Fin (s + 2)} (hij : i ≤ j) :
    δ I (s + 1) j.succ ≫ δ I s i = δ I (s + 1) i.castSucc ≫ δ I s j := by sorry

alias «GlobalTheory».«Strata».«δ_comp_δ» := P2M_GlobalTheory_Strata___comp___fe59630e6dc8
