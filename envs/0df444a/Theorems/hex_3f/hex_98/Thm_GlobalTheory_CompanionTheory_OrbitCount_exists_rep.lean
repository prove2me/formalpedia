-- Prove2me | Theorems.hex_3f.hex_98.Thm_GlobalTheory_CompanionTheory_OrbitCount_exists_rep
-- name    : GlobalTheory.CompanionTheory.OrbitCount.exists_rep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:57:12.789368+00:00
-- url     : https://prove2.me/theorems/3f98c886-0a8d-52d1-acea-5ba4b29f59a1
-- title:
--   Orbit Count: exists rep
-- statement:
--   The Orbit Count construction uses the exists rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L247-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L247-L254

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_9c.hex_7a.Thm_GlobalTheory_BesselCompare_exists_rep
import Theorems.hex_fb.hex_f3.Thm_GlobalTheory_LocLanglands_Laws_exists_rep
import Theorems.hex_03.hex_8f.Thm_GlobalTheory_WeilDeligne_WD_exists_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]
variable {Z L : Subgroup H} {Δ M : Subgroup (H × H)}

theorem GlobalTheory.CompanionTheory.OrbitCount.exists_rep (hΔ : ∀ g, g ∈ Δ ↔ g.1 = g.2 ∧ g.1 ∈ Z) (hM : ∀ g, g ∈ M ↔ g.1 ∈ L ∧ g.2 ∈ L)
    (Q : DoubleCoset.Quotient (Δ : Set (H × H)) (M : Set (H × H))) :
    ∃ h : H, DoubleCoset.mk Δ M (Quotient.out (proj Z L Δ M Q), h) = Q := by sorry
