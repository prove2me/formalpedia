-- Prove2me | Theorems.hex_25.hex_d4.Thm_GlobalTheory_SSCont_continuous_of_continuous_trace
-- name    : GlobalTheory.SSCont.continuous_of_continuous_trace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:09:53.571299+00:00
-- url     : https://prove2.me/theorems/25d424d9-694f-5e80-8eeb-c7ceae71ab24
-- title:
--   SSCont: continuous of continuous trace
-- statement:
--   The SSCont construction uses the continuous of continuous trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousOfContinuousTrace.lean#L60-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousOfContinuousTrace.lean#L60-L69

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_a9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfContinuousTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.PsChar
open GlobalTheory GlobalTheory.SSCont
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}

theorem GlobalTheory.SSCont.continuous_of_continuous_trace : ∀ (Γ k : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Field k] [CharZero k] [TopologicalSpace k] [IsTopologicalRing k] (n : ℕ) (r : Γ →* GL (Fin n) k), IsSSRep r → Continuous (fun g => ((r g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace) → Continuous r := by sorry
