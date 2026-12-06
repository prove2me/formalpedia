-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BcAcris.toQ_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:37:08.640911+00:00
-- url     : https://prove2.me/submissions/99e366ba-ad09-4a86-bde8-afaa0a31f941

import Mathlib
import Definitions.hex_64.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_BWMorL
import Definitions.hex_c7.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_OB
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_bb.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilpotentIdentityMorphismCompatStatement
import Definitions.hex_b1.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAcrisTruncatedWittStatement
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c0.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrisZeroSurjective
import Theorems.hex_3c.hex_72.Thm_GlobalTheory_CompanionTheory_BcAcris_oB_bot
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext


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
variable {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L))
variable {Λ : Type} [CommRing Λ] (c : Λ →+* b.R)
namespace GlobalTheory.CompanionTheory.BcAcris
theorem _root_.solution (T : Q.FullSubcategory) : Function.Bijective ((toQ Q c).τ T) := by
  constructor
  · intro x y h
    have h1 : Ideal.Quotient.mk ((oB Q).S T) (show (sP Q).A.obj T from x) = Ideal.Quotient.mk _ (show (sP Q).A.obj T from y) :=
      congrArg Subtype.val h
    have h2 := Ideal.Quotient.eq.1 h1
    rw [oB_bot, Ideal.mem_bot] at h2
    exact sub_eq_zero.1 h2
  · rintro ⟨v, hv⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨x, Subtype.ext rfl⟩
end GlobalTheory.CompanionTheory.BcAcris
