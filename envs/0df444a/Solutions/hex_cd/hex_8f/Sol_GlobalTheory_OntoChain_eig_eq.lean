-- Prove2me | solution 1 for GlobalTheory.OntoChain.eig_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:53:39.579189+00:00
-- url     : https://prove2.me/submissions/8a1d6fc5-3f08-4cb4-a25a-395a9f69c1ed

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Theorems.hex_a0.hex_fa.Thm_P2M_GlobalTheory_OntoChain_mem_eigenspace_iff__74408e313520
import Theorems.hex_1c.hex_a5.Thm_GlobalTheory_OntoChain_mem_base_iff
import Theorems.hex_90.hex_d2.Thm_GlobalTheory_OntoChain_levelChar_spec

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
open GlobalTheory GlobalTheory.OntoChain
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
variable (c : OnConst) (a : ChainArgs D.what₂.LL (Fin D.R.m) R.nW)
variable {R F}
namespace GlobalTheory.OntoChain
theorem _root_.solution (h : R.grp_levels F) (j : Fin D.R.m) :
    eig ((onOf R F c a).ρ j) (onOf R F c a).U (onOf R F c a).ψ = (R.FW j).typeP F.P0 F.ψ0⁻¹ := by
  ext x
  have e1 : x ∈ eig ((onOf R F c a).ρ j) (onOf R F c a).U (onOf R F c a).ψ ↔ ∀ u : uni R,
      twRep (R.FW j) (mirIncl R u) x =
        ((psiU (Res R) (rankPred D.R) (levelChar R F) _ (u : Mir R) : 𝓞 D.what₂.LL) : D.what₂.LL) • x := by
    unfold eig
    rw [Submodule.mem_iInf]
    exact forall_congr' fun u => sub_eq_zero
  refine e1.trans (Iff.trans ?_ (mem_eigenspace_iff₂ (R.FW j) F.P0 F.ψ0⁻¹ x).symm)
  constructor
  · rintro hx ⟨g, hg⟩
    obtain ⟨u, hu, rfl⟩ := (mem_base_iff h g).1 hg
    rw [← (levelChar_spec h).val u hu hg]
    exact hx ⟨u, hu⟩
  · intro hx u
    have hg := (mem_base_iff h _).2 ⟨u.1, u.2, rfl⟩
    rw [(levelChar_spec h).val u.1 u.2 hg]
    exact hx ⟨_, hg⟩
end GlobalTheory.OntoChain
