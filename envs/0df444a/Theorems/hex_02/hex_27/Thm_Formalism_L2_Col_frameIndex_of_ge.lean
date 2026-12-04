-- Prove2me | Theorems.hex_02.hex_27.Thm_Formalism_L2_Col_frameIndex_of_ge
-- name    : Formalism.L2.Col.frameIndex_of_ge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:36:09.718935+00:00
-- url     : https://prove2.me/theorems/0227e3fb-01db-5885-a766-bd6ce80b05a2
-- title:
--   Col: frame Index of ge
-- statement:
--   The Col construction uses the frame Index of ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FrameEntryAuxiliarySuperdiagonal.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FrameEntryAuxiliarySuperdiagonal.lean#L32-L34

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_51.hex_78.Def_Formalism_LocalToGlobal_Columns_FrameEntryAuxiliarySuperdiagonal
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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.frameIndex_of_ge {k₀ c n s : ℕ} (h : k₀ + c ≤ s) : LocE.fIdx k₀ c n s = s - c := by sorry
