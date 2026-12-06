-- Prove2me | solution 1 for GlobalTheory.EisCTMid.ht_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:18:27.548487+00:00
-- url     : https://prove2.me/submissions/00910652-ca5e-4dc9-ae5a-db098740a7d8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_39.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermRationalUnipotent
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.EisCTMid
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.EisCTMid
theorem _root_.solution {x : Matrix (Fin n) (Fin 1) E} {L : Submodule (𝓞 E) (Fin n → E)} {a : GL (Fin n) (AF F ⊗[F] E)}
    {h : GAd σ J → ℝ} (hI : IsIwaHtG σ J x L a h) {p : GAd σ J} {l : (AF F ⊗[F] E)ˣ}
    (hp : (matHom _ σ J p).1 * adMat F x = l.1 • adMat F x) (m : GAd σ J) :
    h (p * m) = (absE F E l : ℝ) * h m := by
  obtain ⟨p', l', hp', k, hk, rfl⟩ := hI.1 m
  have e : (matHom _ σ J (p * p')).1 * adMat F x = (l * l').1 • adMat F x := by
    rw [Units.val_mul]; exact stab_mul hp hp'
  rw [← mul_assoc, hI.2 _ _ e k hk, hI.2 p' l' hp' k hk, map_mul, NNReal.coe_mul]
end GlobalTheory.EisCTMid
