-- Prove2me | Theorems.hex_28.hex_e6.Thm_Formalism_L2_Col_ChainCounts_prod_rowSG
-- name    : Formalism.L2.Col.ChainCounts.prod_rowSG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:19:15.979976+00:00
-- url     : https://prove2.me/theorems/28e65194-4cbb-5149-9a7f-e02f40e3c9d1
-- title:
--   Chain Counts: prod row SG
-- statement:
--   The Chain Counts construction uses the prod row SG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L414-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L414-L417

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

theorem Formalism.L2.Col.ChainCounts.prod_rowSG (hPr : Pr.Ok) (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) (D : ℕ) :
    ∏ P : rowSG Pr sel mu, Ideal.absNorm P.1.asIdeal ^ D = (Pr.g 0 * Pr.g 1) ^ (X.f * D) := by sorry
