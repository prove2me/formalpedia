-- Prove2me | solution 1 for GlobalTheory.RegSch.StdPos.hE_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:43:30.442399+00:00
-- url     : https://prove2.me/submissions/96a6f5c8-1cf7-4a0e-ba3b-63a529f34ee0

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_b9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGoodCompatThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.StdPos
open Formalism.UG (cT bc cT_mul cT_one)
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n r m : ℕ}
  (J : Matrix (Fin n) (Fin n) E)
omit [NumberField F] [NumberField E]
theorem solution {P : Matrix (Fin n) (Fin m) E} {G : Matrix (Fin m) (Fin m) E} {Q : Matrix (Fin m) (Fin n) E}
    (h : G * Q = cT (σ : E →+* E) P * J) (u : Fin m → E) (y : Fin n → E) : hE σ J (P *ᵥ u) y = hE σ G u (Q *ᵥ y) := by
  have h0 : ∀ {k : ℕ} (K : Matrix (Fin k) (Fin k) E) (x y : Fin k → E), hE σ K x y = (fun i => σ (x i)) ⬝ᵥ K *ᵥ y :=
    fun K x y => by simp [hE, Formalism.UG.hform, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have e : (fun i => σ ((P *ᵥ u) i)) = (fun i => σ (u i)) ᵥ* cT (σ : E →+* E) P := by
    ext i; simp [cT, mulVec, vecMul, dotProduct, mul_comm]
  rw [h0, h0, mulVec_mulVec, h, e, ← dotProduct_mulVec, mulVec_mulVec]
