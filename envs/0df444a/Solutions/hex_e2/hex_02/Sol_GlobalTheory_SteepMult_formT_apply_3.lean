-- Prove2me | solution 3 for GlobalTheory.SteepMult.formT_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:48.60602+00:00
-- url     : https://prove2.me/submissions/d52a48cd-26a7-4366-987c-b5785f96d733

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.SteepMult
variable {R S : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
theorem solution (k : ℕ) (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (Ψ Φ : (Fin k → NC R S) → W) :
    formT k B Ψ Φ = ∑ g, B (Ψ g) (Φ g) := by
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
  | (try unfold formT; first | rfl | simp_all | ring | omega | grind | aesop)
