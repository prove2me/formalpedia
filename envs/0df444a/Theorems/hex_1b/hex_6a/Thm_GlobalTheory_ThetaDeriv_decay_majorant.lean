-- Prove2me | Theorems.hex_1b.hex_6a.Thm_GlobalTheory_ThetaDeriv_decay_majorant
-- name    : GlobalTheory.ThetaDeriv.decay_majorant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T23:08:05.181656+00:00
-- url     : https://prove2.me/theorems/1b6a832f-11e1-5b0b-82ee-0b3d95e0d8b9
-- title:
--   Theta Deriv: decay majorant
-- statement:
--   The Theta Deriv construction uses the decay majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtHeisenbergOperatorThetaTransformRealLi.lean#L15-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtHeisenbergOperatorThetaTransformRealLi.lean#L15-L37

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_a3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpaceStatement
import Definitions.hex_2e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSummableMajorantRationalVectorsLocallyUnif
import Definitions.hex_e1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSymplecticFormRealOneParamLineEqZeroStatement
import Definitions.hex_30.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtSchrodingerLinePureTensorZeroStatement
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtHeisenbergOperatorThetaTransformRealLi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaDeriv

theorem GlobalTheory.ThetaDeriv.decay_majorant {F : Type} [Field F] [NumberField F] {N : ℕ} (hF : IsTotallyReal F)
    {Φ : (Fin N → AF F) → ℂ} (hΦ : Decay Φ) (ω : Set (Fin N → AF F)) (hω : IsCompact ω) :
    ∃ C : ℝ, ∃ c : (Fin N → F) → ℝ, Summable c ∧ (∀ ξ, 0 ≤ c ξ) ∧
      ∀ ξ, ∀ y ∈ ω, ‖Φ (rat ξ + y)‖ ≤ C * c ξ := by sorry
