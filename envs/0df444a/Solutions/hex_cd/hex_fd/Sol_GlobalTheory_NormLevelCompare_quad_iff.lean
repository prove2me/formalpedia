-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.quad_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:36:37.242733+00:00
-- url     : https://prove2.me/submissions/276b0da9-80c8-4819-b519-21faa31b19c3

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (d : ℕ) (K : Type) [Field K] [NumberField K] (δ : K) :
    IndefiniteRowSideFullHecke.IdeleNormTraceForm.IsPrimeImagQuad d K δ ↔ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsQuadField K d δ := by
  unfold IndefiniteRowSideFullHecke.IdeleNormTraceForm.IsPrimeImagQuad IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsQuadField
  tauto
end GlobalTheory.NormLevelCompare
