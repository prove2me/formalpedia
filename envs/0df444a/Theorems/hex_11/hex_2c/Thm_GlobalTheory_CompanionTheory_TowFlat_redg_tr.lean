-- Prove2me | Theorems.hex_11.hex_2c.Thm_GlobalTheory_CompanionTheory_TowFlat_redg_tr
-- name    : GlobalTheory.CompanionTheory.TowFlat.redg_tr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:21.492847+00:00
-- url     : https://prove2.me/theorems/112c7899-9d53-5055-9309-b47fca1cc748
-- title:
--   Tow Flat: redg tr
-- statement:
--   The Tow Flat construction uses the redg tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean#L105-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean#L105-L111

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
variable (l : ℕ) (Kt : ℕ → Cx.{1} W) (ψ : ∀ n, Cx.Hom (Kt n) (quo l (Kt (n + 1)) n) (RingHom.id W))

theorem GlobalTheory.CompanionTheory.TowFlat.redg_tr {b b' m : ℕ} (hbb : b ≤ b') (hb : b' ≤ m) {c : ℕ} (h : m ≤ c) (i : ℕ) (x : (quo l (Kt m) b').X i) :
    (redg l (Kt c) hbb).f i ((tr l Kt ψ hb h).f i x) =
      (tr l Kt ψ (hbb.trans hb) h).f i ((redg l (Kt m) hbb).f i x) := by sorry
