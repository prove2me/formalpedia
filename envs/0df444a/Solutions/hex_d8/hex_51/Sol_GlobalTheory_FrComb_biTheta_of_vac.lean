-- Prove2me | solution 1 for GlobalTheory.FrComb.biTheta_of_vac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:16:48.577988+00:00
-- url     : https://prove2.me/submissions/ce83cdf9-d13f-4337-82ee-854c57e3c2b7

import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_ed.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiThetaOfVac
import Theorems.hex_c1.hex_35.Thm_GlobalTheory_FrComb_eq_two_smul
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_6e.hex_c8.Thm_GlobalTheory_LatOpen_isOpen_nsmul_latO
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FrComb
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.FrComb
theorem _root_.solution {A S A' : HSp D} {LA : Submodule (𝓞 D.host.E) (Fin A.rank → D.host.E)}
    {LS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {LA' : Submodule (𝓞 D.host.E) (Fin A'.rank → D.host.E)}
    (hLA : IsSelfDualC A LA) (hLS : IsSelfDualC S LS) (hLA' : IsSelfDualC A' LA') {C : WO A S → WO S A' → ℂ}
    (hv : IsBiVac ψ A S A' LA LS LA' C) (hs : IsBiSmooth C) : IsBiTheta ψ A S A' C := by
  refine ⟨hv.cont, hs, fun γ u v => ((hv.left v).1.quasi γ u), fun γ u v => ((hv.right u).1.quasi γ v), ?_, ?_⟩
  · refine ⟨latNbhd A S LA LS, GlobalTheory.LatOpen.isOpen_nsmul_latO D A S LA LS hLA hLS 2 two_pos, fun a ha ha' v => ?_⟩
    obtain ⟨l, hl, rfl⟩ := eq_two_smul ha ha'
    exact (hv.left v).2.1 l hl
  · refine ⟨latNbhd S A' LS LA', GlobalTheory.LatOpen.isOpen_nsmul_latO D S A' LS LA' hLS hLA' 2 two_pos, fun a ha ha' u => ?_⟩
    obtain ⟨l, hl, rfl⟩ := eq_two_smul ha ha'
    exact (hv.right u).2.1 l hl
end GlobalTheory.FrComb
