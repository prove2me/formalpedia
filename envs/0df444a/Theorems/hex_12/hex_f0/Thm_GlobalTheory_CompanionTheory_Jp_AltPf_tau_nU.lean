-- Prove2me | Theorems.hex_12.hex_f0.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_tau_nU
-- name    : GlobalTheory.CompanionTheory.Jp.AltPf.tau_nU
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:53:32.043286+00:00
-- url     : https://prove2.me/theorems/12f03d79-1aa5-5f75-a1ce-f110fccd6333
-- title:
--   Alt Pf: tau n U
-- statement:
--   The Alt Pf construction uses the tau n U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L76-L79

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]

theorem GlobalTheory.CompanionTheory.Jp.AltPf.tau_nU (w : Lˣ) (y : Matrix (Fin n) (Fin n) L) :
    tauM w * nU y = nU ((w⁻¹ : Lˣ).1 • y) * tauM w := by sorry
