-- Prove2me | solution 2 for GlobalTheory.WeilL2Words.word_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:35:30.296916+00:00
-- url     : https://prove2.me/submissions/4fba0f94-68d6-439f-9ae6-cfb0f8a1d666

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.WeilL2Words
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable [Invertible (2 : AdeleRing (𝓞 F) F)]
theorem solution (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ) (Φ : (κ → AdeleRing (𝓞 F) F) → ℂ) :
    word F ψ [] Φ = Φ := by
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
  | (try unfold word; first | rfl | simp_all | ring | omega | grind | aesop)
