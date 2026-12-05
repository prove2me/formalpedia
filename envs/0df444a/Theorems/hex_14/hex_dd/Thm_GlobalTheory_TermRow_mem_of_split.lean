-- Prove2me | Theorems.hex_14.hex_dd.Thm_GlobalTheory_TermRow_mem_of_split
-- name    : GlobalTheory.TermRow.mem_of_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:40:40.587484+00:00
-- url     : https://prove2.me/theorems/14dd690d-a9aa-5ce8-9e51-8bfa486aaf4e
-- title:
--   Term Row: mem of split
-- statement:
--   The Term Row construction uses the mem of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticeTermAdaptedNormalForm.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticeTermAdaptedNormalForm.lean#L44-L51

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_be.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeTermAdaptedNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.TermRow
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem GlobalTheory.TermRow.mem_of_split {T : E} (F : Formalism.MainNotions.S.FlagG S r T) (𝔡 : Ideal (𝓞 E)) (Λ L : Submodule (𝓞 E) S.V)
    (f : Fin r → S.V)
    (hΛ : Λ = Formalism.L2.SG.Saturated.latSpan (aaI 𝔡) F.e ⊔ L ⊔
      Formalism.L2.SG.Saturated.latSpan (fun a => (aaI 𝔡 a)⁻¹) f) :
    ∀ a, ∀ x ∈ aaI 𝔡 a, x • F.e a ∈ Λ := by sorry
