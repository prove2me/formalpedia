-- Prove2me | Theorems.hex_09.hex_b3.Thm_ThetaInjectivity_GlobalTheory_CompanionTheory_ThetaInj_theta_transform_injOn
-- name    : ThetaInjectivity.GlobalTheory.CompanionTheory.ThetaInj.theta_transform_injOn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T04:30:46.962532+00:00
-- url     : https://prove2.me/theorems/09b3765b-4c97-5292-8d93-5861ac774a2b
-- title:
--   Theta Inj: theta transform inj On
-- statement:
--   The Theta Inj construction uses the theta transform inj On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformInjOnAdelicSchwartzSpace.lean#L34-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformInjOnAdelicSchwartzSpace.lean#L34-L55

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_ad.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTransportAdelicSchwartzThetaTrans
import Definitions.hex_14.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformInjOnAdelicSchwartzSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ThetaInjectivity
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ThetaInjectivity.GlobalTheory ThetaInjectivity.GlobalTheory.CompanionTheory ThetaInjectivity.GlobalTheory.CompanionTheory.ThetaInj

theorem ThetaInjectivity.GlobalTheory.CompanionTheory.ThetaInj.theta_transform_injOn : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (κ : Type) [Fintype κ],
    ∀ Φ ∈ GlobalTheory.WeilM.schA D.host.F κ, ∀ Φ' ∈ GlobalTheory.WeilM.schA D.host.F κ,
      (∀ w, GlobalTheory.WeilM.thetaSum D.host.F (GlobalTheory.WeilM.schr ψ w Φ) = GlobalTheory.WeilM.thetaSum D.host.F (GlobalTheory.WeilM.schr ψ w Φ')) →
      Φ = Φ' := by sorry
