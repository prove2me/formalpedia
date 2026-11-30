-- Prove2me | Theorems.hex_1d.hex_da.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_gram_det_ne
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.gram_det_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:18:13.369146+00:00
-- url     : https://prove2.me/theorems/1dda8d37-67b3-5485-a6e4-b3760bcb2c64
-- title:
--   Cc: gram det ne
-- statement:
--   The Cc construction uses the gram det ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordH.lean#L120-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordH.lean#L120-L136

import Definitions.hex_7a.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordQ
import Definitions.hex_c1.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordH
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
variable {E : Type} [Field E] [NumberField E] [StarRing E]
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.gram_det_ne (S : HSpace E) (b : Module.Basis (Fin S.rank) E S.V) :
    Matrix.det (fun i j ↦ S.hT (b i) (b j) : Matrix (Fin S.rank) (Fin S.rank) E) ≠ 0 := by sorry
