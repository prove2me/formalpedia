-- Prove2me | Theorems.hex_04.hex_3b.Thm_Formalism_FourierDecayAlt_P_CutMP_StepB_stepB_pt
-- name    : Formalism.FourierDecayAlt.P.CutMP.StepB.stepB_pt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:18:46.817293+00:00
-- url     : https://prove2.me/theorems/043b60dd-f423-5726-8256-64246b7b0b72
-- title:
--   Step B: step B pt
-- statement:
--   The Step B construction uses the step B pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepB.lean#L107-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepB.lean#L107-L241

import Definitions.hex_1f.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepBRules
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_dd.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtNormPow
import Definitions.hex_c8.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepB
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.StepB
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open scoped ContDiff
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.StepB.stepB_pt (z z' : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (hz' : inWb k r z') {D : Set (Mx k r)}
    (hD : IsOpen D) (hN : ∀ g ∈ Glev k r 0 ∩ D, ∀ n ∈ Nlev k r 0, n * g ∈ D)
    {f : Mx k r → E} (hf : SmoothLev k r 0 D f) (hLf : LeftEq k r z 0 D f) (hRf : RightEq k r z' 0 D f)
    {c : Fin r → ℂ} (hc : c ∈ OmX r) {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r))
    (hcD : wCell k r (Fin.last r) c * g ∈ D) (l : ℕ) (hl : l + 2 ≤ r) (s t : Fin (k + 1)) (u : ℂ) :
    qminorOp (EH k r) (rowsN k r ⟨l, by omega⟩ s) (rowsN k r ⟨l, by omega⟩ t) u f (wCell k r (Fin.last r) c * g) =
      u • qminorOp (EH k r) (rowsN k r ⟨l + 1, by omega⟩ s) (rowsN k r ⟨l + 1, by omega⟩ t) (u - 1) f
          (wCell k r (Fin.last r) c * g) +
        pOp ⟨l, by omega⟩ (fun c' => qminorOp (EH k r) (rowsN k r ⟨l + 1, by omega⟩ s)
          (rowsN k r ⟨l + 1, by omega⟩ t) (u - 1) f (wCell k r (Fin.last r) c' * g)) c -
        (c ⟨l + 1, by omega⟩ / c ⟨l, by omega⟩) • qminorOp (EH k r) (rowsN k r ⟨l + 2, by omega⟩ s)
          (rowsN k r ⟨l + 2, by omega⟩ t) (u - 1 - 1) f (wCell k r (Fin.last r) c * g) := by sorry
