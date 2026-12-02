-- Prove2me | Theorems.hex_13.hex_38.Thm_GlobalTheory_CompanionTheory_TowFlat_nug_redg
-- name    : GlobalTheory.CompanionTheory.TowFlat.nug_redg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:21.682771+00:00
-- url     : https://prove2.me/theorems/1338e42b-f93e-5995-9ccb-15ebc405998e
-- title:
--   Tow Flat: nug redg
-- statement:
--   The Tow Flat construction uses the nug redg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean#L56-L62

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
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
variable {l : ℕ}

theorem GlobalTheory.CompanionTheory.TowFlat.nug_redg (L : Cx.{1} W) {a c : ℕ} (h : a ≤ c) (h1 : a + 1 ≤ c + 1)
    (hk : ∀ i (x : L.X i), ((l : W) ^ (c + 1)) • x = 0) (i : ℕ) (x : (quo l L (a + 1)).X i) :
    (nug l L h).f i ((redg l L (Nat.le_succ a)).f i x) = (prj l L c).f i ((mulc l L h1 hk).f i x) := by sorry
