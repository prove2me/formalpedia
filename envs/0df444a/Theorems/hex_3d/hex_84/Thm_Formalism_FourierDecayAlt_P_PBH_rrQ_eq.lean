-- Prove2me | Theorems.hex_3d.hex_84.Thm_Formalism_FourierDecayAlt_P_PBH_rrQ_eq
-- name    : Formalism.FourierDecayAlt.P.PBH.rrQ_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:05:21.625834+00:00
-- url     : https://prove2.me/theorems/3d84096b-8ba2-5a4b-abec-51313aed0184
-- title:
--   PBH: rr Q eq
-- statement:
--   The PBH construction uses the rr Q eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OuterProductMatrix.lean#L400-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OuterProductMatrix.lean#L400-L404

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

theorem Formalism.FourierDecayAlt.P.PBH.rrQ_eq (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) :
    ct x + rrQ (((cb x, cy y), dy y) : Bq k j ρ) (cm x) = r0 x y := by sorry
