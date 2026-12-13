-- Prove2me | solution 2 for BSLambda.iterBlock_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:09.638219+00:00
-- url     : https://prove2.me/submissions/135a6e33-82f1-4e77-8572-13503642d8a4

module
public import Definitions.hex_6b.hex_37.Def_LeanPool_BlockSpectralSensitivity_Defs_Sensitivity
public import Definitions.hex_77.hex_9a.Def_LeanPool_BlockSpectralSensitivity_Composition
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open Function
universe u
theorem solution {V ι : Type*} [DecidableEq V] (blk : ι → Finset V)
    (t : IterCoord ι 0) : iterBlock blk 0 t = (Finset.univ : Finset PUnit) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold PUnit; first | rfl | simp_all | ring | omega | grind | aesop)
