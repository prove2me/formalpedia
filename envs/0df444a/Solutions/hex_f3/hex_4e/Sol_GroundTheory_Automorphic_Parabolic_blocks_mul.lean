-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.blocks_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:13:51.264053+00:00
-- url     : https://prove2.me/submissions/45f86d6f-6dc1-4523-8904-1de537205e89

import Mathlib
import Definitions.hex_39.hex_28.Def_GroundTheory_AutomorphicForms_AdmissibleInduction
import Definitions.hex_b8.hex_1e.Def_GroundTheory_AutomorphicForms_Cartan
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Theorems.hex_2b.hex_54.Thm_GroundTheory_Automorphic_Parabolic_blocks_blockAssemble
import Theorems.hex_88.hex_27.Thm_GroundTheory_Automorphic_Parabolic_blockAssemble_blocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel
variable {n : ℕ} {α : Type*} [LinearOrder α] (β : Fin n → α)
variable (R : Type*) [CommRing R]
variable {β R}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {X Y : Matrix (Fin n) (Fin n) R} (hX : ∀ i j, β i ≠ β j → X i j = 0)
    (hY : ∀ i j, β i ≠ β j → Y i j = 0) :
    blocks β R (X * Y) = blocks β R X * blocks β R Y := by
  conv_lhs => rw [← blockAssemble_blocks hX, ← blockAssemble_blocks hY, ← map_mul]
  rw [blocks_blockAssemble]
end GroundTheory.Automorphic.Parabolic
