-- Prove2me | Theorems.hex_11.hex_f6.Thm_det_polynomial_harmonic
-- name    : det_polynomial_harmonic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T14:40:16.207791+00:00
-- url     : https://prove2.me/theorems/11f6564e-6d35-4c42-ad93-0aa3d493303e
-- title:
--   det polynomial harmonic: det polynomial harmonic
-- statement:
--   The det polynomial harmonic construction uses the det polynomial harmonic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/TaylorDiscriminants/DiscriminantEstimates/DiscriminantTheorems/FormPartialDerivatives.lean#L16-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/TaylorDiscriminants/DiscriminantEstimates/DiscriminantTheorems/FormPartialDerivatives.lean#L16-L152

import Mathlib
import Definitions.hex_7c.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_PerpVecPerpSt
import Definitions.hex_59.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantLemmas_PerpendicularDeterminants_DetMemSubalgebra
import Definitions.hex_3a.hex_ef.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantLemmas_PerpendicularDeterminants_PerpVecOfPerp
import Definitions.hex_7f.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_FormPartialDerivatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem det_polynomial_harmonic : ReciprocityTheory.ChartRestriction.G.TB.DetPolyHarmSt := by sorry
