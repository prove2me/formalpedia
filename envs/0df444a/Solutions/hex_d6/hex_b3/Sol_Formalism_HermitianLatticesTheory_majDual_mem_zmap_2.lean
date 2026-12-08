-- Prove2me | solution 2 for Formalism.HermitianLatticesTheory.majDual_mem_zmap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:55:11.622304+00:00
-- url     : https://prove2.me/submissions/4114ec06-0ae2-43ae-af81-dc8e3b4e20b2

import Mathlib
import Definitions.hex_e4.hex_9d.Def_Formalism_HermitianLattices_StatementMaj
import Definitions.hex_12.hex_6b.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MajLattice
import Definitions.hex_c3.hex_fe.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MajDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped nonZeroDivisors
noncomputable section
open Formalism Formalism.HermitianLatticesTheory
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι]
theorem solution {R W : Type*} [Ring R] [Module R V] [AddCommGroup W] (f : V →+ W)
    (M : Submodule R V) (w : W) : w ∈ zmap f M ↔ ∃ y ∈ M, f y = w := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
