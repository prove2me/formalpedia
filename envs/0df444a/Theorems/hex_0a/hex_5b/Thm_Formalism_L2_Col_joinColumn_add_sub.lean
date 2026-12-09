-- Prove2me | Theorems.hex_0a.hex_5b.Thm_Formalism_L2_Col_joinColumn_add_sub
-- name    : Formalism.L2.Col.joinColumn_add_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:20:42.048481+00:00
-- url     : https://prove2.me/theorems/0a5bb56c-c843-5653-8afc-a3a580254755
-- title:
--   Col: join Column add sub
-- statement:
--   The Col construction uses the join Column add sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L185-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L185-L190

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

theorem Formalism.L2.Col.joinColumn_add_sub {n' c' n c : ℕ} (x₀ z : HomE E n' n) (y' : Sp E n) (v : Sp E (n' + c')) :
    joinCol (c' := c') (c := c) (x₀ + z) y' v - joinCol (c' := c') (c := c) x₀ y' v =
      Loc.inX E n c (z (LinearMap.funLeft E E (Fin.castAdd c') v)) := by sorry
