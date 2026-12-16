-- Prove2me | solution 1 for GlobalTheory.SiegTanShift.isLocalRing_sq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:26:18.334596+00:00
-- url     : https://prove2.me/submissions/e4a7d642-f5c6-46f0-a0a6-bf6e298958b9

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChange
import Definitions.hex_ce.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSiegelObjectDeterminedOverArtinianPinchStatement
import Definitions.hex_75.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialSquareZeroExtensionPullbackStatement
import Definitions.hex_19.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelObjectTangentShiftConstancyDirectionIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegTanShift
theorem _root_.solution (K : Type) [Field K] : IsLocalRing (TrivSqZeroExt K (K × K)) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun x => ?_)
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst]
  by_cases hx : x.fst = 0
  · right; simp [hx]
  · left; exact isUnit_iff_ne_zero.mpr hx
