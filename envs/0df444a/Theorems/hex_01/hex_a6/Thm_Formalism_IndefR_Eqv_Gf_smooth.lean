-- Prove2me | Theorems.hex_01.hex_a6.Thm_Formalism_IndefR_Eqv_Gf_smooth
-- name    : Formalism.IndefR.Eqv.Gf_smooth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:09:17.907978+00:00
-- url     : https://prove2.me/theorems/01a6cc3d-ec54-5d09-9e34-732f9a4e2fb9
-- title:
--   Eqv: Gf smooth
-- statement:
--   The Eqv construction uses the Gf smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SobDer.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SobDer.lean#L70-L73

import Definitions.hex_9a.hex_af.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobSympl
import Definitions.hex_a8.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobPhase
import Definitions.hex_83.hex_b2.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IterEqOfRange
import Definitions.hex_15.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}
variable {ψ : AddChar (AF D.host.F) ℂ} {Λ : Ainf D.host.F →+ ℂ} (hΛ : Continuous Λ)
  (hψΛ : ∀ z : AF D.host.F, z.2 = 0 → ψ z = Complex.exp (Λ z.1))
  {L : (Fin k → ℝ) →+ WO S T} (hL : IsRealFrame L)
include hΛ hψΛ hL

theorem Formalism.IndefR.Eqv.Gf_smooth {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (x : WO S T) : ContDiff ℝ ∞ (Gf ψ L f x) := by sorry
