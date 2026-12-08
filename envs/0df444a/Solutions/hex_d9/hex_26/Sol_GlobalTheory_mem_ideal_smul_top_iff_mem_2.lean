-- Prove2me | solution 2 for GlobalTheory.mem_ideal_smul_top_iff_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:58:09.518069+00:00
-- url     : https://prove2.me/submissions/e3eb5e4a-cb63-4b41-b47a-b300dccee4f7

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HenselRootsCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
theorem solution {V : Type} [CommRing V] (I : Ideal V) (x : V) :
    x ∈ I • (⊤ : Submodule V V) ↔ x ∈ I := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
