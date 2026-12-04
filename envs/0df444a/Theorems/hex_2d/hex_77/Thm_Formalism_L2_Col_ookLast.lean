-- Prove2me | Theorems.hex_2d.hex_77.Thm_Formalism_L2_Col_ookLast
-- name    : Formalism.L2.Col.ookLast
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:21:48.98592+00:00
-- url     : https://prove2.me/theorems/2d77ebb1-aa77-57e3-99aa-403a3918862e
-- title:
--   Col: ook Last
-- statement:
--   The Col construction uses the ook Last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOneOk.lean#L111-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOneOk.lean#L111-L124

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_Columns_ChainOneOkL
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_8f.hex_97.Def_Formalism_LocalToGlobal_Columns_ChainOneOk
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S)

theorem Formalism.L2.Col.ookLast {m2 : ℕ} (hm : R.m = m2 + 2) :
    cOf R m2 = 1 ∧ cOf R (m2 + 1) = 0 ∧ R.k ≤ R.N m2 ∧ R.k ≤ R.r ∧ R.r + (m2 + 1 - 1) * R.t = R.N m2 + cOf R m2 ∧
      R.r + (m2 + 1 - 1) * R.t ≤ R.N (m2 + 1) + cOf R (m2 + 1) := by sorry
