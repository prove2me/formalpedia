-- Prove2me | Theorems.hex_0e.hex_b5.Thm_GlobalTheory_Mem_Col2_levGAt_of_le
-- name    : GlobalTheory.Mem.Col2.levGAt_of_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:44:21.189541+00:00
-- url     : https://prove2.me/theorems/0eb5af02-a6de-5bd4-9ee1-62c315346252
-- title:
--   Col2: lev GAt of le
-- statement:
--   The Col2 construction uses the lev GAt of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CongruenceLevelEqDepthSucc.lean#L429-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CongruenceLevelEqDepthSucc.lean#L429-L433

import Mathlib
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (P : LevFam X.E X.K R.r Pr.vGs)
variable (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))

theorem GlobalTheory.Mem.Col2.levGAt_of_le (Tp : TopLev X Pr R (QE sel (mu : Chr X.F X.E X.K))) {j : ℕ} (h : R.m ≤ j) (b : Idx sel mu L j) :
    levGAt sel mu L Tp j b = Tp.levG j := by sorry
