-- Prove2me | solution 3 for GlobalTheory.WigSep.ell_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:01:47.812127+00:00
-- url     : https://prove2.me/submissions/8a957c2a-180b-4658-9e46-0f44255b6975

import Definitions.hex_68.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Tpr
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_a0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorCompactActionDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.WigSep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
theorem solution (π : CuspSub E a) (Ξ : AlgRep E a) (g : GA E a) (i : Fin Ξ.d) (φ : π.V) (v : Fin Ξ.d → ℂ) :
    ell π Ξ g i (φ ⊗ₜ v) = φ.1.1 g * v i := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ell; first | rfl | omega | ring | norm_num | simp_all | grind)
