-- Prove2me | solution 1 for GlobalTheory.FlagPairChain.exists_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:36:37.751043+00:00
-- url     : https://prove2.me/submissions/32ba9a56-32ec-4ad5-ab71-0d9737cf2819

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowup
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_71.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsomorphismPullbackCompStatement
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoFlagPairSubbundleCompatStatement
import Definitions.hex_c4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairConnectedNormal
import Theorems.hex_4b.hex_f4.Thm_GlobalTheory_FlagPairChain_exists_gen
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_2d.hex_28.Thm_GlobalTheory_CoordToExt_Refines_exists_gen
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4a.hex_16.Thm_GlobalTheory_FieldDescentGen_exists_gen
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_15.hex_89.Thm_GlobalTheory_FlagChain_exists_update
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_28.hex_0c.Thm_GlobalTheory_FrameUnif_ThetaPtEx_exists_gen
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_01.hex_42.Thm_GlobalTheory_KS_DlogPol_exists_gen
import Theorems.hex_95.hex_4d.Thm_GlobalTheory_Mem_FieldsEx_exists_gen
import Theorems.hex_57.hex_17.Thm_GlobalTheory_MulFiniteAny_exists_gen
import Theorems.hex_2b.hex_95.Thm_GlobalTheory_SW_Lev_exists_gen
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0b.hex_99.Thm_GlobalTheory_ThetaBundleSym_exists_gen
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_c7.hex_2a.Thm_GlobalTheory_WeightGen_HasGen_exists_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_20.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_exists_gen
import Theorems.hex_bc.hex_66.Thm_ReciprocityTheory_PGsh_Up_U3_exists_gen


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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory.VB (IsVB IsSubbundle)
open GlobalTheory GlobalTheory.FlagPairChain
open GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.FlagChain GlobalTheory.FlagPairExists
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.FlagPairChain
theorem _root_.solution {Z : Model O} {E E' : Z.X.Modules} {φ : Z.GenIso E E'} {r : ℕ}
    (P : FlagPair φ r) (j : Fin (r + 1)) {H H' : Z.X.Modules} {κ : H ⟶ E} {κ' : H' ⟶ E'}
    (ψ : Z.GenIso H H') (hψ : ψ.hom ≫ Z.genRes.map κ' = Z.genRes.map κ ≫ φ.hom)
    (hs : IsSubbundle κ) (hs' : IsSubbundle κ') (hv : IsVB H j) (hv' : IsVB H' j)
    (hl : j ≠ Fin.last r)
    (h₁ : ∀ i : Fin r, i.succ = j → Le (P.fl.ι i.castSucc) κ)
    (h₁' : ∀ i : Fin r, i.succ = j → Le (P.fl'.ι i.castSucc) κ')
    (h₂ : ∀ i : Fin r, i.castSucc = j → Le κ (P.fl.ι i.succ))
    (h₂' : ∀ i : Fin r, i.castSucc = j → Le κ' (P.fl'.ι i.succ)) :
    ∃ Q : FlagPair φ r, Same (Q.fl.ι j) κ ∧ Same (Q.fl'.ι j) κ' ∧
      ∀ i, i ≠ j → Same (Q.fl.ι i) (P.fl.ι i) ∧ Same (Q.fl'.ι i) (P.fl'.ι i) := by
  classical
  obtain ⟨g, g₁, g₂⟩ := FlagChain.exists_update P.fl j hs hv hl h₁ h₂
  obtain ⟨g', g₁', g₂'⟩ := FlagChain.exists_update P.fl' j hs' hv' hl h₁' h₂'
  have hgen : ∀ i, ∃ χ : Z.GenIso (g.F i) (g'.F i),
      χ.hom ≫ Z.genRes.map (g'.ι i) = Z.genRes.map (g.ι i) ≫ φ.hom := fun i => by
    by_cases hi : i = j
    · subst hi
      exact exists_gen φ g₁ g₁' ψ hψ
    · exact exists_gen φ (g₂ i hi) (g₂' i hi) (P.gen i) (P.gen_ι i)
  choose χ hχ using hgen
  exact ⟨⟨g, g', χ, hχ⟩, g₁, g₁', fun i hi => ⟨g₂ i hi, g₂' i hi⟩⟩
end GlobalTheory.FlagPairChain
