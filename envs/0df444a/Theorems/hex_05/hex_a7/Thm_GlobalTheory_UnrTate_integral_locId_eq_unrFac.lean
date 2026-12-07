-- Prove2me | Theorems.hex_05.hex_a7.Thm_GlobalTheory_UnrTate_integral_locId_eq_unrFac
-- name    : GlobalTheory.UnrTate.integral_locId_eq_unrFac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:40:24.730019+00:00
-- url     : https://prove2.me/theorems/05a7d58d-9178-53d0-876a-743c39d9f34f
-- title:
--   Unr Tate: integral loc Id eq unr Fac
-- statement:
--   The Unr Tate construction uses the integral loc Id eq unr Fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitIndicatorIntegralValue.lean#L99-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitIndicatorIntegralValue.lean#L99-L201

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealCountLeOrderStatement
import Definitions.hex_03.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalIdealOfCountLeOrderStatement
import Definitions.hex_c9.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpowStatement
import Definitions.hex_6c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderExistsUnitsStatement
import Definitions.hex_c0.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralIndicatorGeometricStatement
import Definitions.hex_b7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitIndicatorIntegralValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.UnrTate
open Formalism.L2.Host (aboveF finite_aboveF)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnrTate.integral_locId_eq_unrFac : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ν : Chr F E)
    (𝔞 : FractionalIdeal (𝓞 E)⁰ E), 𝔞 ≠ 0 → ∀ v : Pl F, (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v → UnrAt ν w) →
    ∀ s : ℕ, 0 < s → ∀ μ : Measure (idelesAt E (evFin F v)), IsNormE E v μ →
      ∫ l : idelesAt E (evFin F v), Set.indicator {l : idelesAt E (evFin F v) | (unitFin F E v l.1 : Fv F v ⊗[F] E) ∈ GlobalTheory.SnMass.locId v 𝔞}
          (fun l => (ν l.1 : ℂ) * ((absE F E l.1 : ℝ) : ℂ) ^ s) l ∂μ = unrFac ν 𝔞 (s : ℂ) v := by sorry
