-- Prove2me | solution 1 for GlobalTheory.Core.Rk.TowerModel.exists_isDn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:09:30.390601+00:00
-- url     : https://prove2.me/submissions/7bdf0c21-4107-491b-94a1-f4cbd758273a

import Mathlib
import Definitions.hex_d7.hex_91.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepsOnto
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_a7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopMultAndExtVInjective
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_e8.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OntoOfSurjectiveDescents
import Theorems.hex_8f.hex_b7.Thm_GlobalTheory_Core_Rk_TowerModel_cxp_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.TowerModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (W : Tower D)
namespace GlobalTheory.Core.Rk.TowerModel
theorem _root_.solution (P : W.Lv) {T} (hT : T ∈ W.CXP P) : ∃ T₀ ∈ W.CC 0, W.IsDn T T₀ :=
  ⟨_, (W.thDn ⟨T, cxp_le W P hT⟩).2, cxp_le W P hT, rfl⟩
end GlobalTheory.Core.Rk.TowerModel
