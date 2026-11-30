-- Prove2me | solution 1 for GlobalTheory.LFun.heckeVec_rightReg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:13:30.175361+00:00
-- url     : https://prove2.me/submissions/ca4537d0-a3d8-4765-aef6-a167475d0e2a

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_82.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumDosetIndSmul
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep
variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {ρ : Representation ℂ G V} {K : Subgroup G} {h : G → ℂ} {x : V}
namespace GlobalTheory.LFun
theorem _root_.solution (hK : IsCommensurated K) (hh : h ∈ Hecke ℂ K) (φ : G → W) :
    heckeVec (rightReg ℂ G W) K h φ = hAct K h φ := by
  funext g
  exact (LinearMap.proj (R := ℂ) (φ := fun _ : G => W) g).toAddMonoidHom.map_finsum (finite_heckeVec hK hh _ φ)
end GlobalTheory.LFun
