-- Prove2me | solution 1 for GlobalTheory.DetNorm.det_cT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:32:26.957737+00:00
-- url     : https://prove2.me/submissions/db9663ef-3955-4310-961e-413baae50135

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_47.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneTmulSmulEqAddOfAlgebraMapEqAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.DetNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdFrames GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices Formalism.BasicNotions.Examples₂ Formalism.IndefR.Datum
variable {D : D7}
namespace GlobalTheory.DetNorm
theorem _root_.solution {A : Type} [CommRing A] (σ : A →+* A) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n A) :
    (Formalism.UG.cT σ M).det = σ M.det := by
  unfold Formalism.UG.cT
  rw [Matrix.det_transpose, RingHom.map_det]
  rfl
end GlobalTheory.DetNorm
