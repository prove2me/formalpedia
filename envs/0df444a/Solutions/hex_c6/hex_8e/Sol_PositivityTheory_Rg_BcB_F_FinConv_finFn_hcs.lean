-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FinConv.finFn_hcs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:24.646627+00:00
-- url     : https://prove2.me/submissions/539173e0-ad2d-4ed1-9794-1a62d321a460

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Theorems.hex_82.hex_b0.Thm_PositivityTheory_Rg_BcB_F_FinConv_positionTest
import Theorems.hex_25.hex_c8.Thm_PositivityTheory_Rg_BcB_F_FinConv_fin_one
import Theorems.hex_99.hex_f4.Thm_PositivityTheory_Rg_BcB_F_FinConv_finFn_eq
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_c9.hex_c7.Thm_Formalism_MainNotions_Gaps_LevGap_CongAt_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_BCT_StTw2Add_isOpen_isCompact_KK
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_GKModule_IsAdmissibleSub_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_55.hex_3d.Thm_GroundTheory_Automorphic_MeasurablePartition_IsFine_mono
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.FinConv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.F.FinConv
theorem _root_.solution {S : Set (Pl E)} (hev : ∀ x : Gf E a b, ∀ᶠ i : Slot S in cofinite, i.cp a b x ∈ K2 a b i.pl)
    (hcpt : ∀ C : ∀ i : Slot S, Set (GLw a i.pl × GLw b i.pl), (∀ i, IsCompact (C i)) →
      (∀ᶠ i in cofinite, C i = K2 a b i.pl) → IsCompact {x : Gf E a b | ∀ i : Slot S, i.cp a b x ∈ C i})
    {φ₁ φ₂ : ∀ w : Pl E, GLw a w × GLw b w → ℂ} (h₁ : IsTestP φ₁) (h₂ : IsTestP φ₂) :
    HasCompactSupport (finFn S φ₁ φ₂) := by
  obtain ⟨L, hL, hLe⟩ := positionTest (S := S) h₁ h₂
  have hind := hLe.mono fun i hi => hi.2
  have hC : ∀ i : Slot S, IsCompact (cset φ₁ φ₂ i) := fun i => by
    unfold cset
    by_cases h : sf φ₁ φ₂ i = (K2 a b i.pl : Set (GLw a i.pl × GLw b i.pl)).indicator 1
    · rw [if_pos h]; exact (GlobalTheory.BCT.StTw2Add.isOpen_isCompact_KK a b i.pl).2
    · rw [if_neg h]; exact (hL i).2.2.1
  have hCe : ∀ᶠ i in cofinite, cset φ₁ φ₂ i = K2 a b i.pl := hLe.mono fun i hi => if_pos hi.2
  change IsCompact (closure (Function.support (finFn S φ₁ φ₂)))
  refine IsCompact.closure_of_subset (hcpt _ hC hCe) fun x hx i => ?_
  rw [Function.mem_support, finFn_eq hev hind] at hx
  have hne : sf φ₁ φ₂ i (i.cp a b x) ≠ 0 := fun h0 => hx (finprod_eq_zero _ i h0 (fin_one hev hind x))
  unfold cset
  by_cases h : sf φ₁ φ₂ i = (K2 a b i.pl : Set (GLw a i.pl × GLw b i.pl)).indicator 1
  · rw [if_pos h]
    by_contra hn
    rw [h, Set.indicator_of_notMem hn] at hne
    exact hne rfl
  · rw [if_neg h]; exact subset_tsupport _ hne
end PositivityTheory.Rg.BcB.F.FinConv
