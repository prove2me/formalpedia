-- Prove2me | Theorems.hex_3e.hex_8b.Thm_GlobalTheory_CompanionTheory_EdgeProduct_cupC_glob
-- name    : GlobalTheory.CompanionTheory.EdgeProduct.cupC_glob
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:27:21.942437+00:00
-- url     : https://prove2.me/theorems/3e8bea81-872f-5d1f-9b86-59c89ca0b819
-- title:
--   Edge Product: cup C glob
-- statement:
--   The Edge Product construction uses the cup C glob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecPairApply.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecPairApply.lean#L51-L59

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

theorem GlobalTheory.CompanionTheory.EdgeProduct.cupC_glob (P : Probe C q) {X : Scheme.{0}} (Y : P.Pts X) (i i' : ℤ) (j j' n : ℕ) (h : j + j' = n)
    (a : Sec ((GlobalTheory.EtC.res _ (tw q i)).X (j : ℤ)) X) (b : Sec ((GlobalTheory.EtC.res _ (tw q i')).X (j' : ℤ)) X) :
    (secPair P i i' j j' n h).cupC (add_zero 0) (Y.glob i j a) (Y.glob i' j' b) =
      Y.glob (i + i') n ((twPair q i i').mul X (j : ℤ) (j' : ℤ) (n : ℤ) (by omega) a b) := by sorry
