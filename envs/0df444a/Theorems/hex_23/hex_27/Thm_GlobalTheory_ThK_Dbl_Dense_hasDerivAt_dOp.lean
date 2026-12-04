-- Prove2me | Theorems.hex_23.hex_27.Thm_GlobalTheory_ThK_Dbl_Dense_hasDerivAt_dOp
-- name    : GlobalTheory.ThK.Dbl.Dense.hasDerivAt_dOp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:39:37.919519+00:00
-- url     : https://prove2.me/theorems/2327a434-7a4e-5129-8506-7adf69829e46
-- title:
--   Dense: has Deriv At d Op
-- statement:
--   The Dense construction uses the has Deriv At d Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ExistsRealStructure.lean#L274-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ExistsRealStructure.lean#L274-L292

import Mathlib
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_99.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExtensionEmbeddingEvInfRealAd
import Definitions.hex_98.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_EqZeroOfPiInf
import Definitions.hex_9e.hex_87.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExistsAdelePiInf
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open scoped Classical

theorem GlobalTheory.ThK.Dbl.Dense.hasDerivAt_dOp {κ : Type} [Fintype κ] (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) (a b : κ → AF F)
    (ha : At (evI F) a) (hb : At (evI F) b) (f : SInf F κ) (r) (hr : Rest (evI F) f r) (x) :
    HasDerivAt (fun t : ℝ => schr ψ (realAd F t • a, realAd F t • b) (tens (evI F) f r) x)
      (tens (evI F) (dOp (fun i => evI F (a i)) (fun i => evI F (b i)) f) r x) 0 := by sorry
