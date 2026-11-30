-- Prove2me | Theorems.hex_13.hex_9d.Thm_GlobalTheory_SeenSize_le_vInf
-- name    : GlobalTheory.SeenSize.le_vInf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:18:36.994222+00:00
-- url     : https://prove2.me/theorems/139d35cf-5ef7-5b79-a260-8231cba17366
-- title:
--   Seen Size: le v Inf
-- statement:
--   The Seen Size construction uses the le v Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeAdelicVectorSizeProductMulUnitaryQuotientHeigh.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeAdelicVectorSizeProductMulUnitaryQuotientHeigh.lean#L66-L71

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

theorem GlobalTheory.SeenSize.le_vInf (w : InfinitePlace D.host.F) {n : ℕ} (x : Fin n → AE D) (τ : EmbOver D.host.E w) (j : Fin n) :
    ‖infEmb τ (compInf D.host.F D.host.E w (x j))‖₊ ≤ vInf w x := by sorry
