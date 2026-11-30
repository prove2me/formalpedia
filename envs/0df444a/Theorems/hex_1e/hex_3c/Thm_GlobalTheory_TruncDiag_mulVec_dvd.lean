-- Prove2me | Theorems.hex_1e.hex_3c.Thm_GlobalTheory_TruncDiag_mulVec_dvd
-- name    : GlobalTheory.TruncDiag.mulVec_dvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:51:14.498682+00:00
-- url     : https://prove2.me/theorems/1e3ce1ce-02c3-5160-8617-2b3394b203b8
-- title:
--   Trunc Diag: mul Vec dvd
-- statement:
--   The Trunc Diag construction uses the mul Vec dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfSpan.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfSpan.lean#L93-L96

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DiagonalQuotientEigen
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLines
import Definitions.hex_94.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRescaleEigenSeriesZero
import Definitions.hex_bf.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.SenLines GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen TensorProduct
open GlobalTheory GlobalTheory.TruncDiag

theorem GlobalTheory.TruncDiag.mulVec_dvd {R : Type} [CommRing R] {r : ℕ} (M : Matrix (Fin r) (Fin r) R) (a : R) (y : Fin r → R)
    (hy : ∀ k, a ∣ y k) (u : Fin r) : a ∣ M.mulVec y u := by sorry
