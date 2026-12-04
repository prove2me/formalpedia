-- Prove2me | solution 1 for GlobalTheory.UnifPower.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:10:39.973369+00:00
-- url     : https://prove2.me/submissions/c6f7191d-b045-4fd9-a771-58d5a7cd33a6

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRepresentativesModNsmul
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_d6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RankAndGOfIsPowDeg
import Definitions.hex_15.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UniformisationPowerWithoutExpansionStatement
import Definitions.hex_22.hex_14.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalBoxSecGPre
import Definitions.hex_11.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsBoxSecKOfPull
import Definitions.hex_92.hex_77.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ImportsBis
import Definitions.hex_6d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CrossEq
import Definitions.hex_24.hex_97.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BoxFamLinearIndependent
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFamilyOfStrictMin
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTwistBasisOffPrime
import Definitions.hex_d5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FinrankOfExpBij
import Theorems.hex_b2.hex_07.Thm_GlobalTheory_UnifPower_exists_basis
import Theorems.hex_17.hex_78.Thm_GlobalTheory_UnifPower_finrank_of_expBij
import Theorems.hex_1f.hex_cf.Thm_GlobalTheory_UnifPower_expBij_of_indep
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_1f.hex_08.Thm_GlobalTheory_BoxFamIndep_main
import Theorems.hex_95.hex_8f.Thm_GlobalTheory_BoxFamScalar_main
import Theorems.hex_34.hex_d8.Thm_GlobalTheory_BoxFamily_exists_isBoxFam
import Theorems.hex_ff.hex_05.Thm_GlobalTheory_BoxSpan_exists_basis
import Theorems.hex_15.hex_bc.Thm_GlobalTheory_ExpFun_main
import Theorems.hex_51.hex_7f.Thm_GlobalTheory_ExpInt_main
import Theorems.hex_7b.hex_97.Thm_GlobalTheory_ExpUniq_main
import Theorems.hex_e6.hex_e5.Thm_GlobalTheory_ExpandsBoxPre_main
import Theorems.hex_e1.hex_1b.Thm_GlobalTheory_ExpandsFracLinear_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_50.hex_e4.Thm_GlobalTheory_GenericBoxSpan_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers
import Theorems.hex_b7.hex_7c.Thm_GlobalTheory_PowKernel_main
import Theorems.hex_97.hex_53.Thm_GlobalTheory_PowMap_main
import Theorems.hex_9e.hex_96.Thm_GlobalTheory_PowTorusCoord_main
import Theorems.hex_15.hex_ae.Thm_GlobalTheory_PowUnif_main
import Theorems.hex_5a.hex_f8.Thm_GlobalTheory_PowerThickIso_main
import Theorems.hex_e0.hex_91.Thm_GlobalTheory_PsiEvenBox_main
import Theorems.hex_f1.hex_d3.Thm_GlobalTheory_T_uniformisation_power_without_expansion
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_1b.hex_1d.Thm_GlobalTheory_boxFam_linearIndependent
import Theorems.hex_81.hex_1b.Thm_GlobalTheory_rank_and_g_of_isPowDeg
import Theorems.hex_75.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_H1_dim_unique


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.UnifPower
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (D : DegData V (maximalIdeal V))
namespace GlobalTheory.UnifPower
theorem _root_.solution : Laws → UUStatement → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V],
    UnifPowSt3 (I := maximalIdeal V) := by
  intro hL hU V _ _ _ D A G _ _ U j D' A' G' _ _ pD pA pG
  obtain ⟨U', wL, hyp⟩ := GlobalTheory.T.uniformisation_power_without_expansion hL.globalFns V _ j D D' A A' G G' pD pA pG U.toUnifPre
  have key : ∀ k : ℕ, 1 ≤ k → U'.ExpBij k := by
    intro k hk
    obtain ⟨hbox, hspan⟩ := GenericBoxSpan.main hL V _ j D D' A A' G G' pD pA pG U' U.toUnifPre wL hyp k hk
    have hexp := ExpandsBoxPre.main V _ j D D' A A' G G' pD pA pG U' U.toUnifPre wL hyp k
    have hfam := BoxFamily.exists_isBoxFam hL.globalFns V j D.toPre D'.toPre pD (FractionRing V) k
    obtain ⟨b⟩ := exists_basis D hU k hk
    obtain ⟨b'⟩ := exists_basis D' hU k hk
    have := Module.Finite.of_basis b'
    have e₁ : k ^ (D.toPre.rank + D.toPre.P.g) = k ^ A.g := by
      rw [← finrank_of_expBij D hL U.toUnifPre k hk (U.expand k hk), Module.finrank_eq_card_basis b,
        Fintype.card_fin]
    have e₂ : A'.g = j * A.g :=
      H1.dim_unique _ A'.smoothDim ((PowGrp.powers _ A'.A A.A j pA.toIsPowGrp).2.2.1 A.g A.smoothDim)
        (eSec A'.A (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (FractionRing V)))
    have e₃ : (k ^ (D.toPre.rank + D.toPre.P.g)) ^ j = k ^ A'.g := by rw [e₁, e₂, ← pow_mul, mul_comm]
    obtain ⟨r₁, r₂⟩ := rank_and_g_of_isPowDeg V j D.toPre D'.toPre pD
    choose B hB using fun a : Fin j → Fin (k ^ (D.toPre.rank + D.toPre.P.g)) => hfam fun i => b (a i)
    refine expBij_of_indep D' hL U' k hk ?_ (fun s₀ => ?_) (by rw [← e₃]; simp) B
      (boxFam_linearIndependent V j _ _ pD _ k _ b b.linearIndependent B hB) (fun a => ?_)
    · rw [Module.finrank_eq_card_basis b', Fintype.card_fin, r₁, r₂, ← mul_add, ← e₃, ← pow_mul, mul_comm]
    · obtain ⟨n, c, s, s', hs, hs₀⟩ := hspan s₀
      choose E hE using fun l i => ((U.expand k hk).1 (s l i)).exists
      choose E' hE' using fun l => hfam (E l)
      exact ⟨_, ExpandsFracLinear.main V _ D' A' G' U' k n c s' E' s₀
        (fun l => hexp (s l) (E l) (hE l) (s' l) (E' l) (hs l) (hE' l)) hs₀⟩
    · choose s hs using fun i => ((U.expand k hk).2 (b (a i))).exists
      obtain ⟨s', hs'⟩ := hbox s
      exact ⟨s', hexp s _ hs s' (B a) hs' (hB a)⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hyp
  exact ⟨⟨U', key⟩, ⟨⟨⟨⟨h₁, wL, h₂, h₃, h₄⟩, h₅⟩, h₆⟩⟩⟩
end GlobalTheory.UnifPower
