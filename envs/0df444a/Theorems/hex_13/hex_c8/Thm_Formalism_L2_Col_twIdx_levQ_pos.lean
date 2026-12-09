-- Prove2me | Theorems.hex_13.hex_c8.Thm_Formalism_L2_Col_twIdx_levQ_pos
-- name    : Formalism.L2.Col.twIdx_levQ_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:22:26.846548+00:00
-- url     : https://prove2.me/theorems/13c80263-795b-5c29-8856-8ce59b890479
-- title:
--   Col: tw Idx lev Q pos
-- statement:
--   The Col construction uses the tw Idx lev Q pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwMain.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwMain.lean#L26-L27

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}
open Classical

theorem Formalism.L2.Col.twIdx_levQ_pos {j : ℕ} (hj : j ≠ 0) (b : (twIdx Ch sel mu cst m2).β j) :
    (twIdx Ch sel mu cst m2).levQ j b = twLevQ Ch sel mu cst j ((twSt Ch sel mu cst m2 j).h b) := by sorry
