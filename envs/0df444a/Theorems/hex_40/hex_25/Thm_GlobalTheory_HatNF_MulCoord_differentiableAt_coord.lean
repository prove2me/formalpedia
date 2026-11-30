-- Prove2me | Theorems.hex_40.hex_25.Thm_GlobalTheory_HatNF_MulCoord_differentiableAt_coord
-- name    : GlobalTheory.HatNF.MulCoord.differentiableAt_coord
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:57:48.485169+00:00
-- url     : https://prove2.me/theorems/4025f9a2-bb6d-5e09-91d7-51d5d99a0d4d
-- title:
--   Mul Coord: differentiable At coord
-- statement:
--   The Mul Coord construction uses the differentiable At coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/EulerDerivMultipliersCommuteCoordOps.lean#L111-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/EulerDerivMultipliersCommuteCoordOps.lean#L111-L122

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_21.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EulerDerivMultipliersCommuteCoordOps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open scoped ContDiff
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.MulCoord
noncomputable section
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {π : Q.Mx k r → (Wp →L[ℂ] Wp)} {π' : Q.Mx k r → (Wq →L[ℂ] Wq)}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.HatNF.MulCoord.differentiableAt_coord (Φ : Q.RadSp k r z z' π π') (c : Fin r → ℂ) (g : Q.Mx k r)
    (hx : (c, g) ∈ Q.DomR k r z z') :
    DifferentiableAt ℝ (fun c' => (Φ : Q.Fn k r (Wq →L[ℂ] Wp)) c' g) c := by sorry
