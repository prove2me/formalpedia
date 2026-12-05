-- Prove2me | solution 1 for GlobalTheory.HolDict.VKill.smooth_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:20:35.001383+00:00
-- url     : https://prove2.me/submissions/2bb5a702-d117-4fd2-8626-f4ae5d67e871

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d2.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalLowestKtypeKilledByCompactRootsStatement
import Definitions.hex_6c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormalStatement
import Definitions.hex_1f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKtypeHolomorphicKilledByLoweringRootsStatement
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
import Definitions.hex_2d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameBorelActsExtremalVectorByWeight
import Theorems.hex_84.hex_30.Thm_GlobalTheory_HolDict_VKill_conj_exp
import Theorems.hex_3e.hex_f3.Thm_GlobalTheory_HolDict_VKill_conj_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.VKill
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem solution {P : Mt n} (hP : IsUnit P) (J : Mt n) (σ : Mt n → (H →L[ℂ] H)) (v : H)
    (h : SmoothVec (lieH (Pᴴ * J * P)) (fun g => σ (P * g * P⁻¹)) v) : SmoothVec (lieH J) σ v := by
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hP)
  have h2 : ∀ Y : Mt n, P * (P⁻¹ * Y) = Y := fun Y => by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hd : IsUnit Pᴴ.det := by
    rw [det_conjTranspose]; exact ((Matrix.isUnit_iff_isUnit_det _).1 hP).star
  have h3 : (Pᴴ)⁻¹ * Pᴴ = 1 := Matrix.nonsing_inv_mul _ hd
  have h4 : ∀ Y : Mt n, (Pᴴ)⁻¹ * (Pᴴ * Y) = Y := fun Y => by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  intro k Xs hX
  have := h k (fun i => P⁻¹ * Xs i * P) (fun i => by
    have e : (Xs i)ᴴ * J + J * Xs i = 0 := hX i
    show (P⁻¹ * Xs i * P)ᴴ * (Pᴴ * J * P) + (Pᴴ * J * P) * (P⁻¹ * Xs i * P) = 0
    have e2 : (P⁻¹ * Xs i * P)ᴴ * (Pᴴ * J * P) + (Pᴴ * J * P) * (P⁻¹ * Xs i * P) =
        Pᴴ * ((Xs i)ᴴ * J + J * Xs i) * P := by
      simp only [conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_assoc, h2, h4, Matrix.mul_add, Matrix.add_mul]
    rw [e2, e, Matrix.mul_zero, Matrix.zero_mul])
  simp only [conj_prod hP, List.map_ofFn, Function.comp_def, conj_exp hP] at this
  simp only [Matrix.mul_assoc, h2, h1, Matrix.mul_one] at this
  exact this
