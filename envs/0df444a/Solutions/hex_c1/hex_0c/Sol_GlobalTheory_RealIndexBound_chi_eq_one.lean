-- Prove2me | solution 1 for GlobalTheory.RealIndexBound.chi_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:21:55.33096+00:00
-- url     : https://prove2.me/submissions/801cdc6e-b131-4606-94df-bcf7218eb54a

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_25.hex_16.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_ExistsCharNotOnto
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_3b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
import Theorems.hex_d5.hex_87.Thm_GlobalTheory_OntoChain_eG_mirIncl
import Theorems.hex_1c.hex_a5.Thm_GlobalTheory_OntoChain_mem_base_iff
import Theorems.hex_4f.hex_b4.Thm_GlobalTheory_OntoChain_mem_pi_unip_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.RealIndexBound
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory.OntoChain GlobalTheory.RealIndexBoundProbe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
open GlobalTheory.OnTies Formalism.IndefR.Mult Formalism.IndefR.FWT
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.RealIndexBound
theorem _root_.solution (h1 : R.grp_levels F) (h2 : R.grp_chiW) (i : Fin D.R.m) {g : G} (hg : g ∈ F.P0) : (R.FW i).chi g = 1 := by
  obtain ⟨u, hu, rfl⟩ := (mem_base_iff h1 g).1 hg
  have hm := (mem_pi_unip_iff R _).2 ⟨u, hu, rfl⟩
  apply Units.ext
  apply D.what₂.embLL.injective
  rw [h2, Units.val_one, map_one, eG_mirIncl]
  refine Finset.prod_eq_one fun PP _ => ?_
  have h3 := hm PP (Set.mem_univ _)
  have : Matrix.GeneralLinearGroup.det (mirToGL R u PP) = 1 := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_of_isUpperTriangular (fun a b hab => h3.1 hab)]
    exact Finset.prod_eq_one fun a _ => h3.2 a
  rw [this, map_one, Units.val_one]
end GlobalTheory.RealIndexBound
