-- Prove2me | solution 2 for GlobalTheory.SiegelTor.CycLift.charZero_witt
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:45:33.478209+00:00
-- url     : https://prove2.me/submissions/ac4e8f1e-5e4f-4d80-8af7-c6272ccbcc5d

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteLocalDomainLiftCyclotomicAway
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
open GlobalTheory GlobalTheory.SiegelTor GlobalTheory.SiegelTor.CycLift
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    CharZero (WittVector p K) := by
  haveI : CharZero (WittVector p (ZMod p)) := (WittVector.equiv p).toRingHom.charZero
  exact (RingHom.charZero_iff (WittVector.map_injective _ (ZMod.castHom (dvd_refl p) K).injective)).mp inferInstance
