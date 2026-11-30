-- Prove2me | Theorems.hex_2d.hex_a0.Thm_Formalism_MainNotions_TheoremBConstants_num_G
-- name    : Formalism.MainNotions.TheoremBConstants.num_G
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:30:16.471634+00:00
-- url     : https://prove2.me/theorems/2da024d4-fd7a-5514-9ea5-cf9331697d02
-- title:
--   Theorem BConstants: num G
-- statement:
--   The Theorem BConstants construction uses the num G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L854-L904
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L854-L904

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds

theorem Formalism.MainNotions.TheoremBConstants.num_G (D : D7) (Ch Cb2 b : ℝ) (hCh : 0 ≤ Ch) (hCb2 : 0 ≤ Cb2) (hb : 2 ≤ b) (hka : 0 < kaRe D)
    (hk1 : kaRe D ≤ b ^ Ch) (hk2 : (kaRe D)⁻¹ ≤ b ^ Ch) (A : ℕ)
    (hA : Cb2 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 ≤ A) (x : ℝ) (hx : x ≠ 0) :
    max 1 (1 / (GsC D (kaRe D) * (((∏ i : Fin D.R.rS, alf D i) ^ 2) ^ 2 * x))) ^
        (Cb2 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2) ≤
      b ^ ((3 + 3 * Ch) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 * (Cb2 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2)) *
        max 1 (1 / |x|) ^ A := by sorry
