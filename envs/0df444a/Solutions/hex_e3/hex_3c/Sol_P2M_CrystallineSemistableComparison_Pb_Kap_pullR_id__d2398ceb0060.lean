-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_Pb_Kap_pullR_id__d2398ceb0060
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:53:46.824745+00:00
-- url     : https://prove2.me/submissions/d90d8d66-6269-4f0b-8e01-ee12265b9372

import Mathlib
import Definitions.hex_c2.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_HomPullGoodRHof
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_2e.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_NmHONmPullBBMap
import Theorems.hex_be.hex_51.Thm_CrystallineSemistableComparison_P_prism
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution : ∀ {K : Type} [CommRing K] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K)) (n : ℕ) (x : HdR p n),
    pullR n (𝟙 X) (Category.id_comp p) x = x := by
  intro K _ X p n x
  let m' : CH.Mor (O (smFun X p)) (O (smFun X p)) (RingHom.id K) :=
    ⟨(smMor (𝟙 X) (Category.id_comp p)).functor,
      fun _ => { toFun := fun z => z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, fun _ _ => rfl⟩
  let η : (CH.Mor.id (O (smFun X p))).G ⟶ m'.G :=
    { app := fun T => LevelPullbackIdentities.thHom (L := smFun X p) ⟨fun j => Empty.elim j⟩ rfl (RingHom.id T.B) (fun r => rfl)
        (DPMorphism.id T.δ).isDPMorphism (fun _ h => h)
        (Subtype.ext (Prod.ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun a => LevelPullbackIdentities.qid _ (fun _ h => h) _))
          ((LevelPullbackIdentities.spec_qid _ (fun _ h => h) _).trans (Category.comp_id _).symm)))
      naturality := fun _ _ f => Thick.Hom.ext (RingHom.ext fun _ => rfl) (funext fun j => Empty.elim j) }
  have h1 : (CH.Mor.id (O (smFun X p))).pull n x = x := (CrystallineSemistableComparison.P.pull_comp (CH.Mor.id _) (CH.Mor.id _) n x).2
  have h2 := CrystallineSemistableComparison.P.prism (CH.Mor.id (O (smFun X p))) m' η (fun T x => rfl) n x
  exact h2.symm.trans h1
end CrystallineSemistableComparison.Pb.Kap
