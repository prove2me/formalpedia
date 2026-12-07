-- Prove2me | Theorems.hex_13.hex_78.Thm_PositivityTheory_ThKEnd_Orth_exists_ext
-- name    : PositivityTheory.ThKEnd.Orth.exists_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:30:14.535133+00:00
-- url     : https://prove2.me/theorems/1378380b-78a7-5876-a0a3-1653e78f18b6
-- title:
--   Orth: exists ext
-- statement:
--   The Orth construction uses the exists ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/PairLocOf.lean#L85-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/PairLocOf.lean#L85-L96

import Definitions.hex_0e.hex_a3.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_QhtUnbdd
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_5a.hex_77.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_PairLocOf
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_ee.hex_b2.Thm_Formalism_IndefR_FWT_exists_ext
import Theorems.hex_97.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_RT_Inj_exists_ext
import Theorems.hex_64.hex_73.Thm_GlobalTheory_InfTypeLocal_exists_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open PositivityTheory.ThKEst GlobalTheory.SplitFlip PositivityTheory.KCo
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}
variable {n' : ℕ} {X' : Spc F E n'}

theorem PositivityTheory.ThKEnd.Orth.exists_ext {A A' : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup A'] [Module ℂ A'] (S : Submodule ℂ A)
    (S' : Submodule ℂ A') (P : A → A' → ℂ) (h1 : ∀ a ∈ S, ∀ b ∈ S, ∀ x ∈ S', P (a + b) x = P a x + P b x)
    (h2 : ∀ (c : ℂ) a x, P (c • a) x = c * P a x) (h3 : ∀ a ∈ S, ∀ x ∈ S', ∀ y ∈ S', P a (x + y) = P a x + P a y)
    (h4 : ∀ (c : ℂ) a, ∀ x ∈ S', P a (c • x) = star c * P a x) :
    ∃ L : A →ₗ[ℂ] A' →ₛₗ[starRingEnd ℂ] ℂ, ∀ a ∈ S, ∀ x ∈ S', L a x = P a x := by sorry
