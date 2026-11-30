-- Prove2me | Theorems.hex_14.hex_88.Thm_GlobalTheory_HorSmooth_fderiv_per
-- name    : GlobalTheory.HorSmooth.fderiv_per
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:41:47.79152+00:00
-- url     : https://prove2.me/theorems/14889b18-4d14-41f3-bf01-6ffbc1c75660
-- title:
--   Hor Smooth: fderiv per
-- statement:
--   The Hor Smooth construction uses the fderiv per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HorizontalLiftSmooth.lean#L25-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HorizontalLiftSmooth.lean#L25-L43

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_f1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HorSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ}
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}

theorem GlobalTheory.HorSmooth.fderiv_per (hτ : IsPeriodMap B τ) {b : E} (hb : b ∈ B) (x : Fl g) (v : E) :
    fderiv ℂ (fun b' => per (τ b') x) b v =
      fun j => ∑ i, (x (Sum.inl i) : ℂ) * fderiv ℂ (fun b' => τ b' i j) b v := by sorry
