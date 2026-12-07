-- Prove2me | solution 1 for GlobalTheory.LocFrame.exTo_isNEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:11:48.066711+00:00
-- url     : https://prove2.me/submissions/e82c485d-aea7-4b5c-8473-0d53c69cf01f

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_56.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FourierJacobiAverage
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_13.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemLevelFunOfIsAutFun
import Theorems.hex_d6.hex_4d.Thm_GlobalTheory_LocFrame_downIter_succ
import Theorems.hex_a7.hex_54.Thm_GlobalTheory_LocFrame_upIter_succ
import Theorems.hex_a9.hex_05.Thm_GlobalTheory_LocFrame_exTo_of_ge
import Theorems.hex_97.hex_78.Thm_GlobalTheory_LocFrame_exTo_of_le
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_c7.hex_71.Thm_GlobalTheory_RootEx_Exchange_exchange_isPos
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil
open GlobalTheory.AdelicU (splitProj compFin splitEquiv splitEquivIn splitHom isCMExt_host)
open GlobalTheory.EmbChart (tensAt atPlace idem)
open GlobalTheory.StepData (LatFrame reGL)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocFrame
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
open GlobalTheory.RootEx
variable {k : Type} [Field k] [MeasurableSpace k] {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
  {A A' : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup A'] [Module ℂ A']
  (ν : Measure k) (σ : Representation ℂ (GL (n ⊕ Fin c) k) A)
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [BorelSpace k] [ν.IsAddHaarMeasure]
  {ψ : AddChar k Circle} {σ}
namespace GlobalTheory.LocFrame
theorem _root_.solution (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) (hσ : IsSmoothRep σ) {p q : ℕ} (hp : 1 ≤ p) (hpc : p ≤ c)
    (hq : 1 ≤ q) (hqc : q ≤ c) (l : A →ₗ[ℂ] ℂ) (hl : IsNEquiv ψ p σ l) :
    ∃ l' : A →ₗ[ℂ] ℂ, ⇑l' = exTo ν σ p q l ∧ IsNEquiv ψ q σ l' := by
  have hd (d : ℕ) : ∀ l : A →ₗ[ℂ] ℂ, q + d ≤ c → IsNEquiv ψ (q + d) σ l →
      ∃ l' : A →ₗ[ℂ] ℂ, ⇑l' = downIter ν σ q d l ∧ IsNEquiv ψ q σ l' := by
    induction d with
    | zero => exact fun l _ h => ⟨l, rfl, h⟩
    | succ d ih =>
      intro l h1 h2
      obtain ⟨l₁, e, h3⟩ := (Exchange.exchange_isPos k n c (q + d) (by omega) h1 ψ hψ hψ1 ν A σ hσ).2.1 l h2
      rw [downIter_succ, ← funext e]
      exact ih l₁ (by omega) h3
  have hu (d : ℕ) : p + d ≤ c → ∃ l' : A →ₗ[ℂ] ℂ, ⇑l' = upIter ν σ p d l ∧ IsNEquiv ψ (p + d) σ l' := by
    induction d with
    | zero => exact fun _ => ⟨l, rfl, hl⟩
    | succ d ih =>
      intro h1
      obtain ⟨l₁, e, h3⟩ := ih (by omega)
      obtain ⟨l₂, e', h4⟩ := (Exchange.exchange_isPos k n c (p + d) (by omega) h1 ψ hψ hψ1 ν A σ hσ).1 l₁ h3
      exact ⟨l₂, by rw [upIter_succ, ← e]; exact funext e', h4⟩
  rcases le_total q p with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [exTo_of_ge ν σ h, Nat.add_sub_cancel_left]
    exact hd d l hpc hl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [exTo_of_le ν σ h, Nat.add_sub_cancel_left]
    exact hu d hqc
end GlobalTheory.LocFrame
