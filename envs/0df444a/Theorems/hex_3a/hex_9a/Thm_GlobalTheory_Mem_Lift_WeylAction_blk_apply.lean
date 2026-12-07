-- Prove2me | Theorems.hex_3a.hex_9a.Thm_GlobalTheory_Mem_Lift_WeylAction_blk_apply
-- name    : GlobalTheory.Mem.Lift.WeylAction.blk_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:00:03.235486+00:00
-- url     : https://prove2.me/theorems/3a9ac530-7c75-5d5b-a311-da079f881bd0
-- title:
--   Weyl Action: blk apply
-- statement:
--   The Weyl Action construction uses the blk apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaKernelLieActionThroughWeylAlgebra.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaKernelLieActionThroughWeylAlgebra.lean#L23-L24

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_36.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPointStatement
import Definitions.hex_f9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCcrOperatorsThetaFunctionsStatement
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_33.hex_68.Thm_Formalism_L2_Pj_DatLin_blk_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift GlobalTheory.Mem.Lift.WeylAction
open GlobalTheory.RealWeil
variable {O : Type} [Fintype O] [DecidableEq O] {m n : ℕ}
omit [Fintype O]

theorem GlobalTheory.Mem.Lift.WeylAction.blk_apply (b : O → Matrix (Fin m) (Fin m) ℂ) (a : O → Matrix (Fin n) (Fin n) ℂ) (k l : (Fin m × Fin n) × O) :
    blk b a k l = if k.2 = l.2 then b k.2 k.1.1 l.1.1 * a k.2 l.1.2 k.1.2 else 0 := by sorry
