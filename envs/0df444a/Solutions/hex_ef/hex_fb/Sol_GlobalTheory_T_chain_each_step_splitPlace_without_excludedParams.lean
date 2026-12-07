-- Prove2me | solution 1 for GlobalTheory.T.chain_each_step_splitPlace_without_excludedParams
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:22:55.684511+00:00
-- url     : https://prove2.me/submissions/e0ed89d9-9898-42a0-94a6-3f10f6a1bfeb

import Mathlib
import Definitions.hex_cb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainEachStepSplitPlaceWithoutExcludedParams
import Definitions.hex_6a.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UpNeNSOfUpNe
import Definitions.hex_68.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainEachStepSplitPlaceWithoutExcludedParamsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_44.hex_7b.Thm_GlobalTheory_ChainNS_chainNS_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainNS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, ChainNS D := by
  first | exact @GlobalTheory.ChainNS.chainNS_holds | exact GlobalTheory.ChainNS.chainNS_holds | (intros; apply GlobalTheory.ChainNS.chainNS_holds <;> assumption)
end _root_.GlobalTheory.T
