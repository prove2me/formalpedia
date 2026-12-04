-- Prove2me | solution 1 for GlobalTheory.DetNorm.cpt_iR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:26:12.09369+00:00
-- url     : https://prove2.me/submissions/a7dac539-05db-42f1-8450-497116c9d316

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_47.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneTmulSmulEqAddOfAlgebraMapEqAdd
import Theorems.hex_8e.hex_ba.Thm_GlobalTheory_StdFrames_toAd_spec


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
theorem _root_.solution (Q : HeightOneSpectrum (𝓞 D.host.E)) (a : FiniteAdeleRing (𝓞 D.host.F) D.host.F) :
    cpt Q (iR D a) = GlobalTheory.AdeleBaseChange.locMap D.host.F Q (a (Q.under (𝓞 D.host.F))) := by
  change toAd D ((1 : D.host.E) ⊗ₜ[D.host.F] a) Q = _
  rw [toAd_spec, map_one, one_mul]
  rfl
end GlobalTheory.DetNorm
