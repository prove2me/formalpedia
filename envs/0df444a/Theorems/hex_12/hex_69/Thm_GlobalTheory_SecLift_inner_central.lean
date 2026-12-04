-- Prove2me | Theorems.hex_12.hex_69.Thm_GlobalTheory_SecLift_inner_central
-- name    : GlobalTheory.SecLift.inner_central
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:19:16.901478+00:00
-- url     : https://prove2.me/theorems/1269a3c3-d423-5711-ba34-0a3d97a4f7ae
-- title:
--   Sec Lift: inner central
-- statement:
--   The Sec Lift construction uses the inner central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointIntertwines.lean#L36-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointIntertwines.lean#L36-L53

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointIntertwines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SecLift
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]

theorem GlobalTheory.SecLift.inner_central {G : Type} [Group G] [Fintype G] (ρ : Representation ℂ G Y) (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖) (c : G → ℂ)
    (hc : ∀ g y, (∑ h, c h • ρ h) (ρ g y) = ρ g ((∑ h, c h • ρ h) y)) (y : Y) (hy : (∑ h, c h • ρ h) y = y) (w : Y) :
    ⟪y, (∑ h, c h • ρ h) w⟫_ℂ = ⟪y, w⟫_ℂ := by sorry
