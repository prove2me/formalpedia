-- Prove2me | Theorems.hex_17.hex_44.Thm_GlobalTheory_CompanionTheory_ConeZig_BB_apply
-- name    : GlobalTheory.CompanionTheory.ConeZig.BB_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:56:36.304041+00:00
-- url     : https://prove2.me/theorems/17441995-8dd3-5aca-acaa-d10edf4dee57
-- title:
--   Cone Zig: BB apply
-- statement:
--   The Cone Zig construction uses the BB apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NegOneSmulCancel.lean#L155-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NegOneSmulCancel.lean#L155-L157

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_9b.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvMemOf
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZigzagCompat
import Definitions.hex_9a.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegOneSmulCancel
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
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZig
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
variable {N : ℕ} {W : Fin N → ObjectProperty C} (b : ∀ α, Ch A (W α) 1)

theorem GlobalTheory.CompanionTheory.ConeZig.BB_apply {p q : ℕ} (x : (KK A W).X p q) (i : Idx (p + 2) N) :
    BB b p q x i = bm (cap_le W (Fin.last (p + 1)) i) (LL b i (Fin.last p).castSucc (Fin.last (p + 1))) q
      (x (fc (Fin.last (p + 1)) i)) := by sorry
