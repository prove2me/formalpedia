-- Prove2me | Theorems.hex_2f.hex_64.Thm_GlobalTheory_CompanionTheory_IwUnit_norm_subgroupOf
-- name    : GlobalTheory.CompanionTheory.IwUnit.norm_subgroupOf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:17.100156+00:00
-- url     : https://prove2.me/theorems/2f64de95-6859-5904-92ae-05992eb4c754
-- title:
--   Iw Unit: norm subgroup Of
-- statement:
--   The Iw Unit construction uses the norm subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L43-L46

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {G : Type*} [Group G]

theorem GlobalTheory.CompanionTheory.IwUnit.norm_subgroupOf {H S : Subgroup G} {t : H} (h : (t : G) ∈ Subgroup.normalizer (S : Set G)) :
    t ∈ Subgroup.normalizer ((S.subgroupOf H : Subgroup H) : Set H) := by sorry
