-- Prove2me | Theorems.hex_03.hex_22.Thm_GlobalTheory_EisLine_exists_isAdapted_plane
-- name    : GlobalTheory.EisLine.exists_isAdapted_plane
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T21:02:01.342+00:00
-- url     : https://prove2.me/theorems/032239d2-e9f0-5b8a-bcbf-c67c7e50d10e
-- title:
--   Eis Line: exists is Adapted plane
-- statement:
--   The Eis Line construction uses the exists is Adapted plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/EisensteinIsotropicLine.lean#L37-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/EisensteinIsotropicLine.lean#L37-L76

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open Formalism.UG (cT bc)
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.EisLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}

theorem GlobalTheory.EisLine.exists_isAdapted_plane : ∃ L a,
    IsAdapted σ !![0, 1; 1, 0] (!![1; 0] : Matrix (Fin 2) (Fin 1) E) !![0; 1] L a := by sorry
