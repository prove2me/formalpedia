-- Prove2me | Theorems.hex_43.hex_81.Thm_Formalism_L2_Col_extended_matrix_in_reduction
-- name    : Formalism.L2.Col.extended_matrix_in_reduction
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:20:13.409485+00:00
-- url     : https://prove2.me/theorems/4381bc7a-ce36-55a9-a6d1-39b696ab92df
-- title:
--   Col: extended matrix in reduction
-- statement:
--   The Col construction uses the extended matrix in reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L721-L723
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L721-L723

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.extended_matrix_in_reduction {n c : ℕ} (A A' : Matrix (Fin n) (Fin n) E) (h1 : ciExtM c A * ciExtM c A' = 1) (h2 : ciExtM c A' * ciExtM c A = 1) :
    ciEquiv (ciExtM c A) (ciExtM c A') h1 h2 ∈ Loc.R1 E n c := by sorry
