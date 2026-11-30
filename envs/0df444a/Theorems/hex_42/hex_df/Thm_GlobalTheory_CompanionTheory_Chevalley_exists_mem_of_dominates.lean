-- Prove2me | Theorems.hex_42.hex_df.Thm_GlobalTheory_CompanionTheory_Chevalley_exists_mem_of_dominates
-- name    : GlobalTheory.CompanionTheory.Chevalley.exists_mem_of_dominates
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:18:53.731906+00:00
-- url     : https://prove2.me/theorems/42df5ced-828f-41e7-87e1-f236d2865b74
-- title:
--   Chevalley: exists mem of dominates
-- statement:
--   The Chevalley construction uses the exists mem of dominates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsValuationSubringExtension.lean#L143-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsValuationSubringExtension.lean#L143-L182

import Mathlib
import Definitions.hex_88.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsValuationSubringExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Chevalley
variable {Ω L : Type*} [Field Ω] [Field L]

theorem GlobalTheory.CompanionTheory.Chevalley.exists_mem_of_dominates [IsAlgClosed L] {G : Subring (Ω × L)} (hG : Maximal Functional G)
    [IsLocalRing G] [IsLocalHom (p₂ G)] (V : ValuationSubring Ω) (g : G →+* V)
    (hg : ∀ r, (g r : Ω) = p₁ G r) [IsLocalHom g] (x : V) : ∃ ξ : L, ((x : Ω), ξ) ∈ G := by sorry
