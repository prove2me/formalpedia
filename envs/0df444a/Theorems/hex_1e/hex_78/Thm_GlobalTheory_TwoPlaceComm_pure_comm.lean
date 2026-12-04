-- Prove2me | Theorems.hex_1e.hex_78.Thm_GlobalTheory_TwoPlaceComm_pure_comm
-- name    : GlobalTheory.TwoPlaceComm.pure_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:38:46.504481+00:00
-- url     : https://prove2.me/theorems/1e78091e-fd4d-5159-8d3b-3cad1d17a0ca
-- title:
--   Two Place Comm: pure comm
-- statement:
--   The Two Place Comm construction uses the pure comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockOperatorsDistinctRealPlacesCommuteTheta.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockOperatorsDistinctRealPlacesCommuteTheta.lean#L34-L46

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_0b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockOperatorsDistinctRealPlacesCommuteTheta
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6c.hex_77.Thm_GlobalTheory_OrientedHeis_theta_add
import Theorems.hex_94.hex_4a.Thm_GlobalTheory_OrientedHeis_theta_dRho
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwoPlaceComm
open GlobalTheory.OrientedHeis (theta_add theta_smul theta_dRho)
variable {ι X : Type} {A : ι → (X → ℂ) → (X → ℂ)} {P : (X → ℂ) → Prop}

theorem GlobalTheory.TwoPlaceComm.pure_comm {B : (X → ℂ) → (X → ℂ)} (hadd : ∀ f f', P f → P f' → P (f + f'))
    (hsm : ∀ (a : ℂ) f, P f → P (a • f)) (hA : ∀ i f, P f → P (A i f))
    (Badd : ∀ f f', P f → P f' → B (f + f') = B f + B f') (Bsm : ∀ (a : ℂ) f, P f → B (a • f) = a • B f)
    (hBA : ∀ i f, P f → B (A i f) = A i (B f)) {f : X → ℂ} (hf : P f) (Q : MvPolynomial ι ℂ) :
    B (pureTensorL A f Q) = pureTensorL A (B f) Q := by sorry
