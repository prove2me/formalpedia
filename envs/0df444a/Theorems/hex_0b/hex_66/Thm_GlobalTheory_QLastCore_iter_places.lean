-- Prove2me | Theorems.hex_0b.hex_66.Thm_GlobalTheory_QLastCore_iter_places
-- name    : GlobalTheory.QLastCore.iter_places
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:51:59.49457+00:00
-- url     : https://prove2.me/theorems/0b6663ff-5a3e-5566-944e-b094550f37a6
-- title:
--   QLast Core: iter places
-- statement:
--   The QLast Core construction uses the iter places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawLastTwoStepsAllTwistPlaces.lean#L331-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawLastTwoStepsAllTwistPlaces.lean#L331-L426

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_b8.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawTwistPlaceLastTwoStepsStatement
import Definitions.hex_27.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSupportedSubgroupOfSuppAtSplitPlaceMemStatement
import Definitions.hex_4f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIdAtOfSupp
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_e1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawCombinationsOperatorDatum
import Definitions.hex_42.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelExistsForContinuous
import Definitions.hex_97.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsAllTwistPlaces
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_43.hex_7e.Thm_Formalism_FourierDecayAlt_P_FiniteSumLocalExpansion_conv
import Theorems.hex_64.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx1_conv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_21.hex_13.Thm_Formalism_L2_SG_Pf_RedConj0Pf_comb
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_5c.hex_cd.Thm_GlobalTheory_NormSum_Pair_eqv
import Theorems.hex_94.hex_da.Thm_GlobalTheory_SeeSaw_PerSumProof_conv
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb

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
noncomputable section
open GlobalTheory GlobalTheory.QLastCore
set_option maxHeartbeats 4000000

theorem GlobalTheory.QLastCore.iter_places {D : D7} {c : Comm D} {v : VCom c} {t : Tup c} {w : VTup t} (F : QFam v t) (hc : c.Is) (ht : t.Is)
    (hv : v.Is) (hW : WeilOK (t := t) v) (hF : F.Pins w) (j : ℕ) (h : j + 2 * 0 + 2 = D.R.m)
    (Ψ₁ : WO (c.V j) (c.V (j + 1)) → ℂ) (Ψ₂ : WO (c.V (j + 1)) c.T → ℂ)
    (hΨ₁ : GlobalTheory.FinPl.Vac c.ψ _ _ (v.N j) (v.N (j + 1)) (· ∈ w.Q) Ψ₁)
    (hΨ₂ : GlobalTheory.FinPl.Vac c.ψ _ _ (v.N (j + 1)) v.NT (· ∈ w.Q) Ψ₂)
    (φ : GA D (c.X j) → ℂ) (hφ : IsContAut (c.X j) φ) (α : t.Ch j) (β : t.Ch (j + 1 + 1)) :
    ∀ (n : ℕ) (σ : Fin n → Fin F.r), Function.Injective σ →
    ∀ (c₁ : WO (c.X j) (c.X (j + 1)) →₀ ℂ) (c₂ : WO (c.X (j + 1)) (c.X (j + 1 + 1)) →₀ ℂ),
    (∀ k, ∀ u ∈ c₁.support, IsHalf (1 - ((F.Q (σ k)).q.e + cA D (F.Q (σ k)).q.e)) u) →
    (∀ k, ∀ u ∈ c₂.support, IsHalf (1 - ((F.Q (σ k)).q.e + cA D (F.Q (σ k)).q.e)) u) →
    (∏ k, ((F.Q (σ k)).idx (j + 1) : ℂ)) • c.bl j (t.kom j) (t.kom (j + 1)) φ (biComb c.ψ _ _ _ c₁ c₂
      (c.lst j h (v.τ j h) (t.sBF j 0 h)
        (∑ g ∈ (conv (List.ofFn fun k => (F.Q (σ k)).εL j (F.eqv j α (σ k)))).support,
          conv (List.ofFn fun k => (F.Q (σ k)).εL j (F.eqv j α (σ k))) g •
            t.om j (g, 1) (comb c.ψ _ _ (aconv (List.ofFn fun k => (F.Q (σ k)).eL j)) Ψ₁))
        (comb c.ψ _ _ (aconv (List.ofFn fun k => (F.Q (σ k)).eT j h)) Ψ₂))) =
    ∑ y : (k : Fin n) → (F.Q (σ k)).Ch (j + 1), (∏ k, (F.Q (σ k)).wt (j + 1) (y k)) •
      c.bl j (t.kom j) (t.kom (j + 1)) φ (biComb c.ψ _ _ _
        (aconv (c₁ :: List.ofFn fun k => (F.Q (σ k)).dL j (F.eqv j α (σ k)) (y k)))
        (aconv (c₂ :: List.ofFn fun k => (F.Q (σ k)).dL (j + 1) (y k) (F.eqv (j + 1 + 1) β (σ k))))
        (c.lst j h (v.τ j h) (t.sBF j 0 h) Ψ₁ Ψ₂)) := by sorry
