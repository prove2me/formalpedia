-- Prove2me | Theorems.hex_32.hex_76.Thm_GlobalTheory_CompanionTheory_TowFlat_mulc_mk
-- name    : GlobalTheory.CompanionTheory.TowFlat.mulc_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:50:31.117553+00:00
-- url     : https://prove2.me/theorems/327605e6-e877-4f36-8dbb-a6be0d6e2229
-- title:
--   Tow Flat: mulc mk
-- statement:
--   The Tow Flat construction uses the mulc mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MkOfMemB.lean#L202-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MkOfMemB.lean#L202-L203

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls GlobalTheory.CompanionTheory.LsRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowFlat
variable {W : Type} [CommRing W]

theorem GlobalTheory.CompanionTheory.TowFlat.mulc_mk (l : ℕ) (K : Cx.{1} W) {a c : ℕ} (h : a ≤ c) (hk : ∀ i (x : K.X i), ((l : W) ^ c) • x = 0)
    (i : ℕ) (x : K.X i) : (mulc l K h hk).f i (Submodule.Quotient.mk x) = ((l : W) ^ (c - a)) • x := by sorry
