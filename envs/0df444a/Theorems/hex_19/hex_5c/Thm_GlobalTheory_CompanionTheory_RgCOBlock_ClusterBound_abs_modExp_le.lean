-- Prove2me | Theorems.hex_19.hex_5c.Thm_GlobalTheory_CompanionTheory_RgCOBlock_ClusterBound_abs_modExp_le
-- name    : GlobalTheory.CompanionTheory.RgCOBlock.ClusterBound.abs_modExp_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:06:16.996045+00:00
-- url     : https://prove2.me/theorems/195c7981-81a3-5107-b2fa-bb057b6a9340
-- title:
--   Cluster Bound: abs mod Exp le
-- statement:
--   The Cluster Bound construction uses the abs mod Exp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LevelWeightSumBound.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LevelWeightSumBound.lean#L56-L67

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_24.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LevelWeightSumBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory.CompanionTheory.RgCOBlock
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgCOBlock GlobalTheory.CompanionTheory.RgCOBlock.ClusterBound

theorem GlobalTheory.CompanionTheory.RgCOBlock.ClusterBound.abs_modExp_le {M N : ℕ} (d : Fin M → ℕ) (h : ∑ j, d j = N) (i : Fin M) :
    |modExp (fun j => Fin (d j)) i| ≤ (N : ℤ) := by sorry
