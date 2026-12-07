-- Prove2me | solution 1 for GlobalTheory.MixPer.JacHom.symplOH_mt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:57:28.907476+00:00
-- url     : https://prove2.me/submissions/0f628296-0301-4761-8099-6a313d860470

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_e7.hex_36.Thm_GlobalTheory_MixPer_JacHom_hO_mt
import Theorems.hex_d3.hex_c4.Thm_GlobalTheory_MixModel_symplOH_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.JacHom
variable {D : D7}
variable {S T : HSp D}
namespace GlobalTheory.MixPer.JacHom
theorem _root_.solution (g : GA D T) (x v : WO S T) : symplOH S T (mt T g ⬝ x) (mt T g ⬝ v) = symplOH S T x v := by
  rw [symplOH_eq, symplOH_eq, hO_mt]
end GlobalTheory.MixPer.JacHom
