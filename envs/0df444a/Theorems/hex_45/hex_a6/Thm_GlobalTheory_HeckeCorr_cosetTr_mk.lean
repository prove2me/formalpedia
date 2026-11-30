-- Prove2me | Theorems.hex_45.hex_a6.Thm_GlobalTheory_HeckeCorr_cosetTr_mk
-- name    : GlobalTheory.HeckeCorr.cosetTr_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:01:16.486268+00:00
-- url     : https://prove2.me/theorems/45a6ba3f-36cc-4142-9c41-7665de8e165f
-- title:
--   Hecke Corr: coset Tr mk
-- statement:
--   The Hecke Corr construction uses the coset Tr mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConjMemOfMemHeckeLevel.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConjMemOfMemHeckeLevel.lean#L14-L15

import Mathlib
import Definitions.hex_97.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjMemOfMemHeckeLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HeckeCorr
variable {Gf : Type*} [Group Gf]

theorem GlobalTheory.HeckeCorr.cosetTr_mk (U' U : Subgroup Gf) (g : Gf) (h : ∀ u ∈ U', g⁻¹ * u * g ∈ U) (x : Gf) :
    cosetTr U' U g h (x : Gf ⧸ U') = ((x * g : Gf) : Gf ⧸ U) := by sorry
