-- Prove2me | solution 1 for GlobalTheory.FlatLawsDuality.flatLaws_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:47:11.794741+00:00
-- url     : https://prove2.me/submissions/d8716714-ef38-4432-a1ff-de90f464a12c

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_72.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsPreserveThetaFunctionsStatement
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctionsStatement
import Definitions.hex_0b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceModeStatement
import Definitions.hex_85.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergThetaMixedModelTargetOfMixedModelStatement
import Definitions.hex_c9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinatesOfThetaFunctionAreThetaFunctionsStatement
import Definitions.hex_15.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFlatSchwartzEquivariantStatement
import Definitions.hex_66.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatIntertwinesWeilActionStatement
import Definitions.hex_d0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatSchwartzTargetUnipotentConjBesselCharacterStatement
import Definitions.hex_da.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumDescendsToWittCoreStatement
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsSatisfyFlatLawsFinitePlaces
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_FlatLawsDuality_flatAt_dual
import Theorems.hex_df.hex_df.Thm_GlobalTheory_FlatLawsDuality_flatAt_iso
import Theorems.hex_67.hex_e6.Thm_GlobalTheory_FlatLawsDuality_flatAt_core
import Theorems.hex_08.hex_b2.Thm_GlobalTheory_FlatLawsDuality_flatBF_equiv
import Theorems.hex_eb.hex_99.Thm_GlobalTheory_FlatLawsDuality_flatFB_equiv
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_21.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_equiv
import Theorems.hex_c2.hex_4f.Thm_GlobalTheory_CoefInteg_core
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_FinWeil_IsHeis_iso
import Theorems.hex_e2.hex_a3.Thm_GlobalTheory_InertChar_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_69.hex_ac.Thm_GlobalTheory_IsoCompl_core
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_28.hex_60.Thm_GlobalTheory_T_flatThetaMaps_converge_thetaFunctions
import Theorems.hex_51.hex_d5.Thm_GlobalTheory_T_flatThetaMaps_preserve_thetaFunctions
import Theorems.hex_cc.hex_36.Thm_GlobalTheory_TwFour_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_96.hex_ae.Thm_P2M_GlobalTheory_FinWeilO_IsLatRep_Heisenberg__2f799c0405e1
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatLawsDuality
namespace GlobalTheory.FlatLawsDuality
theorem _root_.solution (D : D7) : GlobalTheory.FinPl.FlatLaws D := by
  intro ψ P
  refine ⟨fun ρ B J s => ?_, fun σ J B s => ?_⟩
  · have hψ : IsStdChar D ψ (-1) := s.weil.std
    exact
      { Heisenberg₂ :=
          { theta := fun f hf => (GlobalTheory.T.flatThetaMaps_preserve_thetaFunctions D (GlobalTheory.T.flatThetaMaps_converge_thetaFunctions D) ψ).1 ρ B J s f hf
            dual := fun f hf a _ ha => flatAt_dual B.d J.d s.vS s.vT s.vU.ν _ _ hψ f hf a ha
            iso := fun f hf ξ _ => flatAt_iso B.d J.d s.vS s.vT s.vU.ν _ _ hψ f hf ξ
            core := fun f hf w _ => flatAt_core B.d J.d s.vS s.vT s.vU.ν _ _ hψ f hf w }
        equiv := fun f hf n hn _ h _ => flatBF_equiv D ψ ρ B J s f hf n hn h }
  · have hψ : IsStdChar D ψ (-1) := s.weil.std
    exact
      { Heisenberg₂ :=
          { theta := fun f hf => (GlobalTheory.T.flatThetaMaps_preserve_thetaFunctions D (GlobalTheory.T.flatThetaMaps_converge_thetaFunctions D) ψ).2 σ J B s f hf
            dual := fun f hf a _ ha => flatAt_dual J.d B.d s.vS s.vT s.vU.ν _ _ hψ f hf a ha
            iso := fun f hf ξ _ => flatAt_iso J.d B.d s.vS s.vT s.vU.ν _ _ hψ f hf ξ
            core := fun f hf w _ => flatAt_core J.d B.d s.vS s.vT s.vU.ν _ _ hψ f hf w }
        equiv := fun f hf n hn _ h _ => flatFB_equiv D ψ σ J B s f hf n hn h }
end GlobalTheory.FlatLawsDuality
