-- Prove2me | solution 2 for GlobalTheory.PDivGroup.toBase_cot_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:58:51.587942+00:00
-- url     : https://prove2.me/submissions/267bed53-d28c-497a-9df0-a4e60421ac26

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv Coalgebra Bialgebra
variable {p : ℕ} {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (G : PDivGroup p R)
theorem solution (n : ℕ) (v : Cot R (G.A n)) :
    ((G.toBase R').app n).cot v = G.cotBase n v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
