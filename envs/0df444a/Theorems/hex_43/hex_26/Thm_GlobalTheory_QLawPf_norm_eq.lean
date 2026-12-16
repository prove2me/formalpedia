-- Prove2me | Theorems.hex_43.hex_26.Thm_GlobalTheory_QLawPf_norm_eq
-- name    : GlobalTheory.QLawPf.norm_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:58:00.248994+00:00
-- url     : https://prove2.me/theorems/43260455-7ef2-5a48-a321-4eb4d3df721a
-- title:
--   QLaw Pf: norm eq
-- statement:
--   The QLaw Pf construction uses the norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawIteratedIntegralLawAtTwistOfFactorisation.lean#L188-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawIteratedIntegralLawAtTwistOfFactorisation.lean#L188-L201

import Mathlib
import Definitions.hex_cd.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsIteratedQuotientIntegralFinsetSum
import Definitions.hex_5e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralIndicatorGivesLocalVacuumSplitPlaceStatement
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegralStatement
import Definitions.hex_be.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepAdelicIntegralFiniteTwistPlacesStatement
import Definitions.hex_63.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawIteratedIntegralLawAtTwistOfFactorisation
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_87.hex_4e.Thm_GlobalTheory_IntTerm_Unip_norm_eq
import Theorems.hex_3c.hex_87.Thm_GlobalTheory_NormSign_norm_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Vac Moves InK Lat Pl latV idAt idOff intAt grpAt grpOff MxAt hand0 SplitPt extS extT)
noncomputable section
open GlobalTheory GlobalTheory.QLawPf
variable {D : D7} {c : Comm D} {v : VCom c} {χ : ℕ → (AE D)ˣ →* Circle}
variable {t : Tup c} {j σ : ℕ} {h : j + 2 * (σ + 1) + 2 = D.R.m} {χz : (AE D)ˣ →* Circle}

theorem GlobalTheory.QLawPf.norm_eq (hv : v.Is) {w : VTup t} (F : QFam v t) (hF : F.Pins w) (n : ℕ) (hn : n < D.R.m) (d : ℕ)
    (hd : ∀ i, n + d = (F.Q i).s + 1) (x : GA D (c.V n)) (hx : x ∈ grpAt (c.V n) (· ∈ w.Q)) :
    (∀ i, IntAt (F.Q i).q.v ((F.Q i).gl n d (hd i)) x) ↔ InK (c.V n) (v.N n) (· ∈ w.Q) x := by sorry
