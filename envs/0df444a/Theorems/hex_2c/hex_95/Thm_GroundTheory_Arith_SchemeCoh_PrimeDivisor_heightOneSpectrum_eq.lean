-- Prove2me | Theorems.hex_2c.hex_95.Thm_GroundTheory_Arith_SchemeCoh_PrimeDivisor_heightOneSpectrum_eq
-- name    : GroundTheory.Arith.SchemeCoh.PrimeDivisor.heightOneSpectrum_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:08:40.002538+00:00
-- url     : https://prove2.me/theorems/2c9531bb-7524-4105-b577-d48a5d9536f4
-- title:
--   Prime Divisor: height One Spectrum eq
-- statement:
--   The Prime Divisor construction uses the height One Spectrum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L44-L49

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
open GroundTheory.Arith.SchemeCoh.PrimeDivisor
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
omit [IsLocallyNoetherian X] [IsNormalScheme X]

theorem GroundTheory.Arith.SchemeCoh.PrimeDivisor.heightOneSpectrum_eq (x : PrimeDivisor X)
    (w : HeightOneSpectrum (X.presheaf.stalk x.point)) : w = x.heightOneSpectrum := by sorry
