-- Prove2me | solution 1 for GlobalTheory.NegPair.high
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:09:18.24294+00:00
-- url     : https://prove2.me/submissions/0ae7fe6b-b0a3-4b3a-999e-7c241327ff28

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_d7.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniformRealThetaIntertwinerChainStep
import Definitions.hex_72.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsItWOfGlobIt
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinerAdjointIsRealThetaIntertwine
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpIffHasInfQ
import Definitions.hex_39.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridColumnParametersNegatedDataARPair
import Theorems.hex_15.hex_b5.Thm_GlobalTheory_NegPair_sLen_ge
import Theorems.hex_06.hex_bc.Thm_GlobalTheory_NegPair_gapQ
import Theorems.hex_16.hex_2f.Thm_GlobalTheory_NegPair_a_add_le
import Theorems.hex_f7.hex_40.Thm_GlobalTheory_NegPair_loc
import Theorems.hex_76.hex_d6.Thm_GlobalTheory_NegPair_cen_bounds
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Chain.RealIt GlobalTheory.PairLift
noncomputable section
open GlobalTheory GlobalTheory.NegPair
open GlobalTheory.Grid
namespace GlobalTheory.NegPair
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) {i : ℕ} (hi : i < D.R.m) {p : ℚ × Bool} (hp : p ∈ (GlobalTheory.Grid.grid D τ).parPi i)
    (hc : ((GlobalTheory.Grid.cen D τ (D.R.m - i) : ℤ) : ℚ) < p.1) : ∃ l < D.R.m - i, p.1 = (GlobalTheory.Grid.grid D τ).a l ∧ p.2 = decide (Even (D.R.m - i - l)) ∧
      (GlobalTheory.Grid.grid D τ).a (D.R.m - i) + (GlobalTheory.Grid.gap D : ℚ) ≤ p.1 := by
  have hg := gapQ D
  have hs : (6 : ℚ) ≤ GlobalTheory.Grid.sLen D := by exact_mod_cast sLen_ge D
  have hN : (0 : ℚ) ≤ (GlobalTheory.Grid.bigN D : ℚ) ^ 3 := by positivity
  obtain ⟨hcl, hcu, hj1⟩ := cen_bounds D τ hi
  rcases loc D τ hi hp with ⟨h1, _⟩ | ⟨l, hl, h1, h2⟩
  · exfalso; linarith
  · refine ⟨l, hl, h1, h2, ?_⟩
    rw [h1]; exact (a_add_le D τ hl)
end GlobalTheory.NegPair
