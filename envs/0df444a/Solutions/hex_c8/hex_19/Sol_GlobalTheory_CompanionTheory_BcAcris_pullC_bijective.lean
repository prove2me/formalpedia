-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BcAcris.pullC_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:26:02.294208+00:00
-- url     : https://prove2.me/submissions/72119b64-d4f3-4612-803d-8b1a273860f7

import Mathlib
import Definitions.hex_64.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_BWMorL
import Definitions.hex_c7.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_OB
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_bb.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilpotentIdentityMorphismCompatStatement
import Definitions.hex_b1.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAcrisTruncatedWittStatement
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c0.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrisZeroSurjective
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


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BcAcris
universe w w'
namespace GlobalTheory.CompanionTheory.BcAcris
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type 1} [Category.{0} C]
    (Q : ObjectProperty C) (hQ : ∀ T, Q T) {F : C ⥤ ModuleCat.{w} R} {F' : Q.FullSubcategory ⥤ ModuleCat.{w'} R'}
    (m : CH.Mor F F' σ) (hG : m.G = Q.ι) (hτ : ∀ T, Function.Bijective (m.τ T)) (n : ℕ) :
    Function.Bijective (m.pullC n) := by
  obtain ⟨G, τ, nat⟩ := m
  obtain rfl : G = Q.ι := hG
  let up : C ⥤ Q.FullSubcategory := Q.lift (𝟭 C) hQ
  constructor
  · intro f g h
    funext s
    have h1 := congrFun h (s ⋙ up)
    exact (hτ (up.obj (s.obj (Fin.last n)))).1 h1
  · intro f'
    refine ⟨fun s => (Equiv.ofBijective _ (hτ (up.obj (s.obj (Fin.last n))))).symm (f' (s ⋙ up)), ?_⟩
    funext s
    exact (Equiv.ofBijective _ (hτ (s.obj (Fin.last n)))).apply_symm_apply (f' s)
end GlobalTheory.CompanionTheory.BcAcris
