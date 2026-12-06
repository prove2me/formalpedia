-- Prove2me | solution 2 for GlobalTheory.Chain.RealLineKFin.dense_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:46:04.68913+00:00
-- url     : https://prove2.me/submissions/794d67c5-66df-4703-9c99-6a451bc9da52

import Mathlib
import Definitions.hex_8c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqMulProdOfPartial
import Definitions.hex_3a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjModelExt
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_17.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealIntertwinerContractionValuesKFinite
import Theorems.hex_b5.hex_bc.Thm_GlobalTheory_Chain_RealLineKFin_sm_stable
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_6c.hex_47.Thm_GlobalTheory_GardingVec_sm_ne_bot
import Theorems.hex_87.hex_10.Thm_GlobalTheory_LowTypeDetermined_dense_of_irred


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealLine
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.RealLineKFin
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace GlobalTheory.Chain.RealLineKFin
theorem _root_.solution (M : DSModel V S) (τ : D.what₂.Tau) : Dense (M.sm τ : Set (M.H τ)) := GlobalTheory.LowTypeDetermined.dense_of_irred (M.ds τ).2.2.2.1 (fun _ hg _ hy => sm_stable M τ hg hy) (GlobalTheory.GardingVec.sm_ne_bot D V S M τ)
end GlobalTheory.Chain.RealLineKFin
