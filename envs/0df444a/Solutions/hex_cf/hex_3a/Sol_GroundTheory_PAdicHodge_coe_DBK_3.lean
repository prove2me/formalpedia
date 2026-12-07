-- Prove2me | solution 3 for GroundTheory.PAdicHodge.coe_DBK
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:00:57.250514+00:00
-- url     : https://prove2.me/submissions/024d28d0-2045-4986-a6ef-74bb3a78870e

import Mathlib
import Definitions.hex_d6.hex_d5.Def_GroundTheory_PAdicHodge_Admissible
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open TensorProduct Module
variable (G F K B : Type*) [Group G] [Field F] [Field K] [CommRing B] [Algebra F K] [Algebra K B]
  [Algebra F B] [IsScalarTower F K B] [MulSemiringAction G B] [SMulCommClass G F B]
  [SMulCommClass G K B]
variable {V : Type*} [AddCommGroup V] [Module F V] (ρ : Representation F G V)
theorem solution : (DBK G F K B ρ : Set (B ⊗[F] V)) = DB B ρ := by 
  rfl
