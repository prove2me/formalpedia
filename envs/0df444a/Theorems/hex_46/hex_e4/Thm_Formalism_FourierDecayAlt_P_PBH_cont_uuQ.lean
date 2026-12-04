-- Prove2me | Theorems.hex_46.hex_e4.Thm_Formalism_FourierDecayAlt_P_PBH_cont_uuQ
-- name    : Formalism.FourierDecayAlt.P.PBH.cont_uuQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:48:53.404652+00:00
-- url     : https://prove2.me/theorems/46e47ca2-6593-5b4d-adc9-4a3d15c4c57d
-- title:
--   PBH: cont uu Q
-- statement:
--   The PBH construction uses the cont uu Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OuterProductMatrix.lean#L184-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OuterProductMatrix.lean#L184-L188

import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
import Definitions.hex_54.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterProductMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.cont_uuQ (cy' : Fin (2 * ρ + k + 1) → ℂ) :
    Continuous (fun cm' : Fin (2 * ρ + k + 1) → Fin j → ℂ => uuQ (k := k) (ρ := ρ) cy' cm') := by sorry
