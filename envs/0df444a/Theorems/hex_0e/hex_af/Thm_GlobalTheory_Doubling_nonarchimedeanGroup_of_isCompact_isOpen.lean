-- Prove2me | Theorems.hex_0e.hex_af.Thm_GlobalTheory_Doubling_nonarchimedeanGroup_of_isCompact_isOpen
-- name    : GlobalTheory.Doubling.nonarchimedeanGroup_of_isCompact_isOpen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:17:37.522108+00:00
-- url     : https://prove2.me/theorems/0eafe35e-1cab-5478-a500-1a773448fe0c
-- title:
--   Doubling: nonarchimedean Group of is Compact is Open
-- statement:
--   The Doubling construction uses the nonarchimedean Group of is Compact is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonarchimedeanGroupOfIsCompactIsOpen.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonarchimedeanGroupOfIsCompactIsOpen.lean#L36-L44

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU

theorem GlobalTheory.Doubling.nonarchimedeanGroup_of_isCompact_isOpen {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [TotallyDisconnectedSpace H] {K : Subgroup H} (hc : IsCompact (K : Set H)) (ho : IsOpen (K : Set H)) :
    NonarchimedeanGroup H := by sorry
