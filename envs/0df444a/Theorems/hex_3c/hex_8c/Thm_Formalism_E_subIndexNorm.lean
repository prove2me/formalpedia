-- Prove2me | Theorems.hex_3c.hex_8c.Thm_Formalism_E_subIndexNorm
-- name    : Formalism.E.subIndexNorm
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:09:27.02995+00:00
-- url     : https://prove2.me/theorems/3c8c9ebf-d87e-493d-a37f-a0fa15375fe4
-- title:
--   E: sub Index Norm
-- statement:
--   The E construction uses the sub Index Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FockGram/SymGramPosSemidef.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FockGram/SymGramPosSemidef.lean#L19-L19

import Definitions.hex_4d.hex_48.Def_Formalism_FockGram_FockGramProofs_FockHerm
import Definitions.hex_78.hex_c0.Def_Formalism_FockGram_FockGramProofs_FockSesq
import Definitions.hex_1f.hex_68.Def_Formalism_FockGram_FockGramProofs_FockPerm
import Definitions.hex_60.hex_8c.Def_Formalism_FockGram_FockGramProofs_DetSymPow
import Definitions.hex_66.hex_e8.Def_Formalism_FockGram_FockGramProofs_SubIndexNorm
import Mathlib
import Definitions.hex_ac.hex_28.Def_Formalism_FockGram_FockGramProofs_CovolGram
import Definitions.hex_01.hex_6e.Def_Formalism_FockGram_FockGramProofs_HermDualOf
import Definitions.hex_b5.hex_55.Def_Formalism_FockGram_FockGramProofs_HermitianTensorMulHermitian
import Definitions.hex_43.hex_a1.Def_Formalism_FockGram_StatementSymPos
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Positive
import Definitions.hex_76.hex_7e.Def_Formalism_FockGram_SymGramPosSemidef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.E

theorem Formalism.E.subIndexNorm : SubIndexNorm := by sorry
