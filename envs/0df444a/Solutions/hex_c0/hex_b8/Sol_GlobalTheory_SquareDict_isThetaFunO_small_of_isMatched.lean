-- Prove2me | solution 1 for GlobalTheory.SquareDict.isThetaFunO_small_of_isMatched
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T09:22:55.140864+00:00
-- url     : https://prove2.me/submissions/22e65571-896f-47ae-a84d-2f7a4c56a49d

import Mathlib
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsGridFr
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_3e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSquareProductRouteBEqExternalProduct
import Definitions.hex_42.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumAdjointNegSourceKernelsAgree
import Definitions.hex_2c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeFockMapThetaVectors
import Definitions.hex_6c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorsOfSmoothThetaStable
import Definitions.hex_b5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallRouteKernelEqCharMulThetaKernel
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_38.hex_7a.Thm_GlobalTheory_FockTheta_ptStable
import Theorems.hex_c2.hex_50.Thm_GlobalTheory_JointHarm_isThetaFunO_of_isThetaAt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.RouteSeesaw GlobalTheory.ChainFr
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.SquareDict
namespace GlobalTheory.SquareDict
theorem _root_.solution {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
    (W : G.Weil) (B : Frames G) (ρ : RealMatch W) (t : T) (i j : Fin D.R.m)
    (Θ : TotT G (routeBig t i j)) (Θ' : TotT G (routeSmall t i j)) (hM : IsMatched B t ρ i j Θ Θ') :
    ∀ d ∈ Θ'.support, IsThetaFunO W.ψ (G.pS (.mu t i j)) (G.pT (.mu t i j)) d.1.2 ∧
      IsThetaFunO W.ψ (G.pS (.chi i j)) (G.pT (.chi i j)) d.2 := by
  classical
  obtain ⟨a, b, τ, τ', n, Φ, -, -, ⟨e, -, ⟨φ₁, φ₂, hloc, -⟩, -⟩, -, rfl⟩ := hM
  intro d hd
  obtain ⟨P, -, hP⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hd)
  obtain ⟨d₀, hd₀, hd₁⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hP)
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hd₁)
  obtain ⟨hA, hB⟩ := hloc d₀ hd₀
  have hv₁ := (ρ.vT_is t i j i.2.le j.2).2.theta
  have hv₂ := (ρ.vX_is i j i.2 j.2.le).2.theta
  have hf₁ := GlobalTheory.JointHarm.isThetaFunO_of_isThetaAt W.ψ_std W.θ_is hA.2 hv₁
  have hf₂ := GlobalTheory.JointHarm.isThetaFunO_of_isThetaAt W.ψ_std W.θ_is hB.2 hv₂
  exact ⟨GlobalTheory.FockTheta.ptStable D W.ψ W.θ W.ψ_std W.θ_is _ _ _ _ _ _ _ P.1.2 hf₁,
    GlobalTheory.FockTheta.ptStable D W.ψ W.θ W.ψ_std W.θ_is _ _ _ _ _ _ _ P.2 hf₂⟩
end GlobalTheory.SquareDict
