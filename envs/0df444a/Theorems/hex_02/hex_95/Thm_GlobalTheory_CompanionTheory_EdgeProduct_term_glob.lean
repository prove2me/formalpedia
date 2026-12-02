-- Prove2me | Theorems.hex_02.hex_95.Thm_GlobalTheory_CompanionTheory_EdgeProduct_term_glob
-- name    : GlobalTheory.CompanionTheory.EdgeProduct.term_glob
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:27:20.395712+00:00
-- url     : https://prove2.me/theorems/0295f600-18dc-5a39-afd7-8d833f25b90a
-- title:
--   Edge Product: term glob
-- statement:
--   The Edge Product construction uses the term glob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecPairApply.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecPairApply.lean#L41-L49

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_7b.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecPairApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EdgeProduct
variable {q : ℕ} {C : Type 1} [Category.{0} C]

theorem GlobalTheory.CompanionTheory.EdgeProduct.term_glob (P : Probe C q) {X : Scheme.{0}} (Y : P.Pts X) (i : ℤ) (j : ℕ)
    (a : Sec ((GlobalTheory.EtC.res _ (tw q i)).X (j : ℤ)) X) {n : ℕ} (s : ComposableArrows C n)
    (g : Fin 1 → Fin (n + 1)) (hg : Monotone g) :
    term ((P.res i).K j) s (Y.glob i j a) g hg = Sec.res (Y.y (s.obj (Fin.last n))) a := by sorry
