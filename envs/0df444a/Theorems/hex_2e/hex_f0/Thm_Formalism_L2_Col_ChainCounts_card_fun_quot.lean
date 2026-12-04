-- Prove2me | Theorems.hex_2e.hex_f0.Thm_Formalism_L2_Col_ChainCounts_card_fun_quot
-- name    : Formalism.L2.Col.ChainCounts.card_fun_quot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:17:58.770652+00:00
-- url     : https://prove2.me/theorems/2ef04027-a54c-5933-961f-eac94ab9680e
-- title:
--   Chain Counts: card fun quot
-- statement:
--   The Chain Counts construction uses the card fun quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L457-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L457-L459

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))

theorem Formalism.L2.Col.ChainCounts.card_fun_quot {n : ℕ} (P : HeightOneSpectrum (𝓞 X.E)) :
    Nat.card (Fin n → Fin n → 𝓞 X.E ⧸ P.asIdeal) = Ideal.absNorm P.asIdeal ^ (n * n) := by sorry
