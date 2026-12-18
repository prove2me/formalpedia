-- Prove2me | Theorems.hex_18.hex_df.Thm_GlobalTheory_CenFrame_local_red
-- name    : GlobalTheory.CenFrame.local_red
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T09:41:49.187357+00:00
-- url     : https://prove2.me/theorems/18dfe13b-c29a-5d71-b7c0-2bf2a8b339d5
-- title:
--   Cen Frame: local red
-- statement:
--   The Cen Frame construction uses the local red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SeriesLocalOfHypothesis.lean#L230-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SeriesLocalOfHypothesis.lean#L230-L283

import Mathlib
import Definitions.hex_bd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompOfOne
import Definitions.hex_ed.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftFormLvlOp
import Definitions.hex_7b.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFrameUnitaryDivisorSplit
import Definitions.hex_e1.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivOutsideListProd
import Definitions.hex_7d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitReductionStandardFrameConj
import Definitions.hex_67.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetOneAddVecMulVecSingle
import Definitions.hex_a8.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOrIsConjPlaceOfOverSplitPlace
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_fa.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitPlaceWPlGw
import Definitions.hex_c9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlacesUnder
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeCongruenceInLevelCharacterOne
import Definitions.hex_35.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsXdAllIff
import Definitions.hex_3e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EventuallyConjunctionMono
import Definitions.hex_50.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PinOfNTrue
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChebSplitNd
import Definitions.hex_96.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CentralOfTameCoupled
import Definitions.hex_b7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProvisionalRowsFurtherCompatibilitiesAtState
import Definitions.hex_b5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeriesLocalOfHypothesis
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_iso
import Theorems.hex_e6.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_iso
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_FinWeil_IsHeis_iso
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_NRows_Inputs_bc
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_d3.hex_8f.Thm_GlobalTheory_Published_DiscreteSpectrumGL_iso
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.RecTie GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.HeightCounting
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CenFrame
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type}
  [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
set_option maxHeartbeats 1000000

theorem GlobalTheory.CenFrame.local_red (hL : R.toLevCh.Is A.μ0) (hPg : ∀ PP ∈ R.Pg, ∃ kv : (Σ k : Fin 2, D.nd.PlG k), PP = D.naut.plGw kv.1 kv.2)
    (i : Fin D.R.m) (t : T) (Pl : LevelP R.Pg D.R.r ℂ) {hF : D.host.F = maximalRealSubfield D.host.E}
    (P : principalLevelFrame.RowPsi (Vc D i) D.R.nV) (hP : R3.StdFrame hF P) {W : Type} [AddCommGroup W] [Module ℂ W]
    (f : Formalism.AUTREP.GAf D.host.E D.R.nV → W) (hf : f ≠ 0) (J : Subgroup (Formalism.AUTREP.GAf D.host.E D.R.nV)) (χ : J →* ℂˣ)
    (hJ : ∀ (κ : J) x, f (x * κ) = ((χ κ : ℂˣ) : ℂ) • f x)
    (hlev : ∀ κ, P.ψ κ ∈ levS (Vc D i) (R.βV i) (datVP R i t Pl) → ∀ x, f (x * κ) = levChi (Vc D i) (R.βV i) (datVP R i t Pl) (P.ψ κ) • f x)
    (kv : Σ k : Fin 2, D.nd.PlG k) (s : ReciprocityTheory.Aut.SplitPlace D.host.E) (hs : s.w = D.naut.plGw kv.1 kv.2)
    (ψ₀ : AddChar (s.v.adicCompletion (maximalRealSubfield D.host.E)) ℂ) (ξ : (s.v.adicCompletion (maximalRealSubfield D.host.E))ˣ →* ℂˣ)
    (h0 : NG.IsPsi0 s ψ₀) (hu : NG.LevelUni J χ s D.R.r ψ₀ ξ) (PP : Formalism.L2.DIV.Pl D.host.E) (hPP : s.w = PP)
    (iso : ZMod (D.host.g kv.1) →+* kP PP) :
    ∃ u : GL (Fin D.R.r) (kP PP), ∀ κ ∈ ReciprocityTheory.Aut.Umax D.host.E D.R.nV, ∀ g : GL (Fin D.R.r) (ZMod (D.host.g kv.1)),
      GlobalTheory.PendOf.IsLiftAt s D.R.r (D.host.g kv.1) g (s.loc D.R.nV κ) →
      redFn (R.βV i) PP (finE (Vc D i) (P.ψ κ)) ∈ blockTri (blkOf D.R.r D.R.t) ∧
        dBlk (blkOf D.R.r D.R.t) 1 (redFn (R.βV i) PP (finE (Vc D i) (P.ψ κ))) = 1 ∧
        upperLeftBlock (r_le_V i) (redFn (R.βV i) PP (finE (Vc D i) (P.ψ κ))) = u * Formalism.UG.bc iso g * u⁻¹ := by sorry
