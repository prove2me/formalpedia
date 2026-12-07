-- Prove2me | solution 1 for P2M_GlobalTheory_NegPair_blockC__le_6308393fd668
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:37:22.004896+00:00
-- url     : https://prove2.me/submissions/3f61873f-1ee4-4aa6-bb34-9b8c442c66b3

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
import Theorems.hex_0d.hex_92.Thm_GlobalTheory_NegPair_sLen_sub_one
import Theorems.hex_05.hex_24.Thm_GlobalTheory_NegPair_a_le_a
import Theorems.hex_44.hex_50.Thm_GlobalTheory_NegPair_cen_near
import Theorems.hex_65.hex_0e.Thm_GlobalTheory_NegPair_mem_blockTP
import Theorems.hex_e1.hex_eb.Thm_GlobalTheory_SignedHC_GridData_a_eq_succ_add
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
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) {j l : ℕ} {x : ℚ} (hl1 : j + 1 ≤ l) (hl2 : l ≤ D.R.m)
    (hb : x ∈ (GlobalTheory.Grid.grid D τ).blockC' l) : x ≤ (GlobalTheory.Grid.grid D τ).a j := by
  have hg := gapQ D
  have hs : (6 : ℚ) ≤ GlobalTheory.Grid.sLen D := by exact_mod_cast sLen_ge D
  have hN : (0 : ℚ) ≤ (GlobalTheory.Grid.bigN D : ℚ) ^ 3 := by positivity
  have hb' := mem_blockTP hb
  change |x - ((GlobalTheory.Grid.cen D τ l : ℤ) : ℚ)| ≤ (((GlobalTheory.Grid.sLen D - 1 : ℕ) : ℚ) - 1) / 2 at hb'
  rw [sLen_sub_one] at hb'
  have hc := cen_near D τ (by omega : 1 ≤ l) hl2
  have h3 := a_le_a D τ hl1
  have h4 := (GlobalTheory.Grid.grid D τ).a_eq_succ_add j
  change _ = _ + ((GlobalTheory.Grid.gap D : ℕ) : ℚ) at h4
  rw [abs_le] at hb' hc
  linarith [hb'.2, hc.2]
end GlobalTheory.NegPair
