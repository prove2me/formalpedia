-- Prove2me | solution 1 for GlobalTheory.LBC.Inh.valuativeExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:33:14.714123+00:00
-- url     : https://prove2.me/submissions/73f9f2ff-50b8-4054-a074-3ede249fa0ca

import Mathlib
import Definitions.hex_06.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsLevelProjLevelProj
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Theorems.hex_a9.hex_e4.Thm_GlobalTheory_LBC_Inh_lt_one_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LBC
open scoped Topology
open GlobalTheory GlobalTheory.LBC GlobalTheory.LBC.Inh
open ValuativeRel Filter
variable {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k'] [Algebra k k']
namespace GlobalTheory.LBC.Inh
theorem _root_.solution (hc : Continuous (algebraMap k k')) : ValuativeExtension k k' :=
  ⟨GroundTheory.LocalField.vle_map_iff_of_valuation_lt_one_iff (algebraMap k k') (lt_one_iff hc)⟩
end GlobalTheory.LBC.Inh
