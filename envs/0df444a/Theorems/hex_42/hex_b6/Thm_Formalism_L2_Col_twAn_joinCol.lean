-- Prove2me | Theorems.hex_42.hex_b6.Thm_Formalism_L2_Col_twAn_joinCol
-- name    : Formalism.L2.Col.twAn_joinCol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:19:19.731922+00:00
-- url     : https://prove2.me/theorems/42b616c5-f23e-5152-ae92-0a75c6a70d8f
-- title:
--   Col: tw An join Col
-- statement:
--   The Col construction uses the tw An join Col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L161-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L161-L177

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}

theorem Formalism.L2.Col.twAn_joinCol {n' c' n c : ℕ} (hc : 1 ≤ c') (x₀ : HomE E n' n) (y' : Sp E n) :
    joinCol (c' := c') (c := c) x₀ y' (Pi.single (⟨n', by omega⟩ : Fin (n' + c')) (1 : E)) = Loc.inX E n c y' := by sorry
