-- Prove2me | Theorems.hex_27.hex_cc.Thm_CompanionTheory_D_Inhab_TypeHW_exists_type
-- name    : CompanionTheory.D.Inhab.TypeHW.exists_type
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:30:04.913315+00:00
-- url     : https://prove2.me/theorems/27cc1251-c970-4fe4-9f88-73b8226834c6
-- title:
--   Type HW: exists type
-- statement:
--   The Type HW construction uses the exists type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeHW.lean#L56-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeHW.lean#L56-L101

import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.TypeHW
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

theorem CompanionTheory.D.Inhab.TypeHW.exists_type {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z)
    {π : Mx k r → (W →L[ℂ] W)} (hπ : IsRepW k r z π) (hu : ∀ h ∈ UWset k r z, ∀ v, ‖π h v‖ = ‖v‖)
    {B0 : Fin k → Fin (2 * r + k + 1) → ℂ} (hB0 : IsFrameOf k r [z] B0) {ν : Fin k → ℂ} {v0 : W} (hv0 : v0 ≠ 0)
    (hw : IsHW (EB π B0) ν v0) (u : ℕ → ℝ)
    (hν : ∀ j : Fin k, (u ((j : ℕ) + 1) : ℂ) = ν j + ((k : ℂ) - 1) / 2 - ((j : ℕ) : ℂ)) :
    ∃ S : Submodule ℂ W, (∀ h ∈ UWset k r z, ∀ v ∈ S, π h v ∈ S) ∧ IsType k r z (res S π) u := by sorry
