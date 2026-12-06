-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.two_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T17:47:01.003219+00:00
-- url     : https://prove2.me/submissions/21312811-eff5-4aed-8895-f47697498290

import Mathlib
import Definitions.hex_a9.hex_1a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsLiftOneSOfLevEqOne
import Definitions.hex_9f.hex_4f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernJBaseChange
import Definitions.hex_23.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullTransport
import Definitions.hex_7b.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleChernClassEqKummerClass
import Definitions.hex_3f.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ForE
import Definitions.hex_d4.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernRestrictionCocycle
import Theorems.hex_70.hex_62.Thm_GlobalTheory_CompanionTheory_FirstChernComparison_pull_transport
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg
namespace CrystallineSemistableComparison.HT
theorem _root_.solution {R : Type} [CommRing R] {C C' C'' : Type 1} [Category.{0} C] [Category.{0} C'] [Category.{0} C'']
    {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R} (m : CH.Mor F F' (RingHom.id R)) (S₀ : SubF F) (S : SubF F') (h₀) (c : R) (h)
    (G : C'' ⥤ C') (x : H S₀.fn 2) (w : Cn ((G ⋙ m.G) ⋙ F) 2)
    (hx : ∃ (z₀ : Cn ((G ⋙ m.G) ⋙ S₀.fn) 2) (hz₀ : d _ 2 z₀ = 0), (∀ s, (show S₀.S _ from z₀ s).1 = w s) ∧
      (cx _).cls z₀ hz₀ = (Mor.restrict S₀.fn (G ⋙ m.G)).pull 2 x)
    (z : Cn (G ⋙ F') 2) (hz : d _ 2 z = 0) (y : H F' 2) (hy : (cx _).cls z hz = (Mor.restrict F' G).pull 2 y)
    (hv : ∀ z' : Cn (G ⋙ F') 2, (∀ s, z' s = m.τ _ (w s)) → ∀ s, z' s = (c • z) s) :
    (Mor.restrict S.fn G).pull 2 ((subMor m S₀ S h₀).pull 2 x) = (Mor.restrict S.fn G).pull 2 ((mulTo c S h).pull 2 y) := by
  obtain ⟨z₀, hz₀, hP, hx⟩ := hx
  obtain ⟨ha, e₂⟩ := GlobalTheory.CompanionTheory.FirstChernComparison.pull_transport S₀.fn S.fn (subMor m S₀ S h₀) G x z₀ hz₀ hx
  obtain ⟨hb, f₂⟩ := GlobalTheory.CompanionTheory.FirstChernComparison.pull_transport F' S.fn (mulTo c S h) G y z hz hy
  refine e₂.symm.trans (Eq.trans ?_ f₂)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun s => Subtype.ext
    ((congrArg (m.τ _) (hP s)).trans (hv (fun s => m.τ _ (w s)) (fun _ => rfl) s))))
end CrystallineSemistableComparison.HT
