-- Prove2me | Theorems.hex_14.hex_dc.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_hsHalf
-- name    : Formalism.HermitianLattices.CumulantEstimateDefs.CumulantEstimates.hsHalf
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:43:59.688982+00:00
-- url     : https://prove2.me/theorems/14dca9f2-b762-4c07-9728-4cb50f673005
-- title:
--   Cumulant Estimates: hs Half
-- statement:
--   The Cumulant Estimates construction uses the hs Half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/HookFormulaTorsion/HilbertSchmidtHalfBound.lean#L86-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/HookFormulaTorsion/HilbertSchmidtHalfBound.lean#L86-L101

import Mathlib
import Definitions.hex_cf.hex_b2.Def_Formalism_GL3MeanSquares_QuadraticFormLowerBound
import Definitions.hex_0e.hex_4b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HilbertSchmidtHalfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.CumulantEstimateDefs Formalism.HermitianLattices.CumulantEstimateDefs.CumulantEstimates
open Finset
open scoped ComplexOrder

theorem Formalism.HermitianLattices.CumulantEstimateDefs.CumulantEstimates.hsHalf : Formalism.HermitianLattices.CumulantEstimateDefs.HilbertSchmidtHalfBound := by sorry
