-- Prove2me | Theorems.hex_17.hex_ce.Thm_GlobalTheory_CongruenceSubgroupIndex_isOpen_congruence_subgroup
-- name    : GlobalTheory.CongruenceSubgroupIndex.isOpen_congruence_subgroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:38:30.709141+00:00
-- url     : https://prove2.me/theorems/17ced3f1-ec8a-5365-8a98-1c4883729925
-- title:
--   Congruence Subgroup Index: is Open congruence subgroup
-- statement:
--   The Congruence Subgroup Index construction uses the is Open congruence subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteIndexZpowersSupCongruence.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteIndexZpowersSupCongruence.lean#L62-L65

import Mathlib
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexZpowersSupCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.CongruenceSubgroupIndex
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GlobalTheory.CongruenceSubgroupIndex.isOpen_congruence_subgroup (γ : ValueGroupWithZero K) (hγ : γ ≤ 1) (h0 : γ ≠ 0) :
    IsOpen (f0 γ hγ h0 : Set Kˣ) := by sorry
