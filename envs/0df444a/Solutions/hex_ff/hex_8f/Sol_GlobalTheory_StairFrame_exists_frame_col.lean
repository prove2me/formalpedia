-- Prove2me | solution 1 for GlobalTheory.StairFrame.exists_frame_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:42:32.463322+00:00
-- url     : https://prove2.me/submissions/2ad17cac-d21c-4fe1-9d1d-4310ff978260

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_d4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPointFrameCharacter
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_1f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedCharacterDetLatticeStabilizerEqOne
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_9a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSplitPointBesselStaircaseLatticeFrame
import Theorems.hex_86.hex_90.Thm_GlobalTheory_StairFrame_exists_frame
import Theorems.hex_50.hex_57.Thm_GlobalTheory_StairFrame_gen_of_count
import Theorems.hex_4c.hex_99.Thm_GlobalTheory_StairFrame_exists_point
import Theorems.hex_86.hex_8d.Thm_GlobalTheory_StairFrame_count_stair
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_d0.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_frame
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_51.hex_56.Thm_GlobalTheory_AbelianProjective_exists_point
import Theorems.hex_aa.hex_63.Thm_GlobalTheory_AdLat_Complete_exists_frame
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_d0.hex_f3.Thm_GlobalTheory_Chain_StepVac_exists_point
import Theorems.hex_38.hex_e4.Thm_GlobalTheory_ChiGrid_Places_under_w
import Theorems.hex_6d.hex_6f.Thm_GlobalTheory_DescentPairing_exists_frame
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_1f.hex_86.Thm_GlobalTheory_OpenSubgroupScheme_exists_point
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_d1.hex_07.Thm_GlobalTheory_PullLinear_exists_point
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_b2.hex_6d.Thm_GlobalTheory_StdFrames_exists_frame
import Theorems.hex_90.hex_3b.Thm_GlobalTheory_TestLat_SlopeModel_exists_frame
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_4e.hex_7d.Thm_GlobalTheory_TwoTorsionPt_exists_point
import Theorems.hex_75.hex_07.Thm_GlobalTheory_VeryAmplePow_exists_frame
import Theorems.hex_32.hex_48.Thm_GlobalTheory_VolPairExists_exists_frame
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.StairFrame
open GlobalTheory.FinPl (SplitPt Frame)
open GlobalTheory.FinPl.FrameLat
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts}
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.StairFrame
theorem _root_.solution (hq : OffQ D) {μ₀ : T} (hL : L.Is μ₀) (G : GridData L sc) (i : ℕ) (h : 1 ≤ i) (h' : i ≤ D.R.m)
    {v : GlobalTheory.FinPl.Pl D} (hv : v ∈ G.pl.S0) :
    ∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k) (_ : IsNonarchimedeanLocalField k)
      (p : SplitPt D k) (β : Frame p (G.V (.grid i 0)) (Fin (G.V (.grid i 0)).rank)) (ϖ : 𝒪[k])
      (κ : Fin (i - 1) → Fin (G.V (.grid i 0)).rank),
      p.v = v ∧ Formalism.L2.NTheta.IsIdemAt p.e (G.pl.w v) ∧
      β.IsLat (G.Λ (.grid i 0)) (Submodule.pi Set.univ fun _ => (1 : Submodule 𝒪[k] k)) ∧
      Irreducible ϖ ∧ Function.Injective κ ∧
      (∀ r j, β.b j (κ r) = (ϖ : k) ^ (G.pl.depth sc v * (r.1 + 1)) * p.pr (incA D ((G.colDec i h h').a j r))) ∧
      ∀ j, j ∉ Set.range κ → ∀ r, ((Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (G.colDec i h h').a *
        (G.V (.grid i 0)).gram).map (fun c => p.pr (incA D c)) * β.b) r j = 0 := by
  obtain ⟨e, he⟩ := G.pl.w_split v hv
  obtain ⟨v', p, π, ϖ, hpv, hpe, hπ, hϖ, hirr⟩ := exists_point he
  rw [G.pl.under_w hv] at hpv
  rw [← hpe] at he
  have hg := fun q : Fin (i - 1) =>
    gen_of_count p he hπ (count_stair hq hL G hv (i - 1) q).1 (count_stair hq hL G hv (i - 1) q).2
  have hϖ0 : emb p π ≠ 0 := by
    rw [← hϖ]
    exact fun h0 => hirr.ne_zero (Subtype.ext h0)
  obtain ⟨β, κ, b1, b2, b3, b4⟩ := exists_frame p (G.colDec i h h') (neg_ne_zero.2 one_ne_zero) (G.sp.P_is i h').sd
    (stairId (G.pl.stA sc) (G.pl.stAbar sc) (i - 1)) (fun q => emb p π ^ (G.pl.depth sc v * (q.1 + 1)))
    (fun q => pow_ne_zero _ hϖ0) (fun q => (hg q).1) (fun q => (hg q).2)
  have hlat : G.Λ (.grid i 0) = (G.colDec i h h').lat (G.sp.P i).lat (stairId (G.pl.stA sc) (G.pl.stAbar sc) (i - 1)) :=
    G.sp.colLat i h h'
  refine ⟨_, _, _, _, _, p, β, ϖ, κ, hpv, he, by rw [hlat]; exact b1, hirr, b2, fun r j => ?_, b4⟩
  rw [hϖ]
  exact b3 r j
end GlobalTheory.StairFrame
