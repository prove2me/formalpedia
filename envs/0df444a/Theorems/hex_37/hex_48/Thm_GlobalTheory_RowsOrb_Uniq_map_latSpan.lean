-- Prove2me | Theorems.hex_37.hex_48.Thm_GlobalTheory_RowsOrb_Uniq_map_latSpan
-- name    : GlobalTheory.RowsOrb.Uniq.map_latSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:22:12.782482+00:00
-- url     : https://prove2.me/theorems/37481d0f-802d-506f-99a1-8c62c16eaf02
-- title:
--   Uniq: map lat Span
-- statement:
--   The Uniq construction uses the map lat Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L314-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L314-L326

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Uniq
variable {D : D7}

theorem GlobalTheory.RowsOrb.Uniq.map_latSpan {r : ℕ} (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) (v : Fin r → (VS D).V) :
    Submodule.map ((γ : (VS D).V →ₗ[D.host.E] (VS D).V).restrictScalars (𝓞 D.host.E))
      (Formalism.L2.SG.Saturated.latSpan aa v) = Formalism.L2.SG.Saturated.latSpan aa (fun a => γ (v a)) := by sorry
