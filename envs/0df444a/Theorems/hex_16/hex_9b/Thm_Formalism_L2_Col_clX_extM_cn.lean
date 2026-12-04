-- Prove2me | Theorems.hex_16.hex_9b.Thm_Formalism_L2_Col_clX_extM_cn
-- name    : Formalism.L2.Col.clX_extM_cn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:23:23.698505+00:00
-- url     : https://prove2.me/theorems/169b9ca8-c20a-5e05-829e-ebaffe4363b7
-- title:
--   Col: cl X ext M cn
-- statement:
--   The Col construction uses the cl X ext M cn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XiFirstLawAllLevels.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XiFirstLawAllLevels.lean#L28-L29

import Definitions.hex_c9.hex_b9.Def_Formalism_LocalToGlobal_Columns_ChainLawXiStmt
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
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

theorem Formalism.L2.Col.clX_extM_cn {n c : ℕ} (A : Matrix (Fin n) (Fin n) E) (i : Fin n) (j : Fin c) : ciExtM c A (Fin.castAdd c i) (Fin.natAdd n j) = 0 := by sorry
