-- Prove2me | Theorems.hex_16.hex_da.Thm_GlobalTheory_SeenSize_vInf_mulVec_le
-- name    : GlobalTheory.SeenSize.vInf_mulVec_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:18:29.992142+00:00
-- url     : https://prove2.me/theorems/16da000e-2789-5d05-b003-79d4457fe6ca
-- title:
--   Seen Size: v Inf mul Vec le
-- statement:
--   The Seen Size construction uses the v Inf mul Vec le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeAdelicVectorSizeProductMulUnitaryQuotientHeigh.lean#L76-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeAdelicVectorSizeProductMulUnitaryQuotientHeigh.lean#L76-L100

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_b2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePlaceRelativeNormLeLocalSizePowStatement
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePlaceRelativeNormLeMaxEmbeddingPowStatement
import Definitions.hex_a0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeigh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal TensorProduct
open GlobalTheory GlobalTheory.SeenSize
variable {D : D7}

theorem GlobalTheory.SeenSize.vInf_mulVec_le (V : HSp D) (g : GA D V) (w : InfinitePlace D.host.F) (x : Fin V.rank → AE D) :
    vInf w (Formalism.L2.Theta.mt V g *ᵥ x) ≤
      ((V.rank : ℝ≥0) + 1) * htInf D.host.F w (Formalism.UG.bc (compInf D.host.F D.host.E w) (matHom V g)) * vInf w x := by sorry
