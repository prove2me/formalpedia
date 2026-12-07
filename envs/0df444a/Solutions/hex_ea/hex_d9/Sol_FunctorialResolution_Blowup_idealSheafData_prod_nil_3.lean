-- Prove2me | solution 3 for FunctorialResolution.Blowup.idealSheafData_prod_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:23:06.956785+00:00
-- url     : https://prove2.me/submissions/1812eb64-8adc-4539-bfbe-17928b7a28a4

import Mathlib
import Definitions.hex_2d.hex_ef.Def_Development_ResolutionOfSingularities_Foundations_Schemes_AffineOpens
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry Opposite
open FunctorialResolution FunctorialResolution.Blowup
theorem solution (X : Scheme.{u}) :
    ([] : List X.IdealSheafData).prod = ⊤ := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
