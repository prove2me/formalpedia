-- Prove2me | solution 1 for GlobalTheory.HolDict.BorelK.det_Jm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:43:49.09531+00:00
-- url     : https://prove2.me/submissions/864ec7f3-902f-477f-a716-2301c2c92920

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalLowestKtypeKilledByCompactRoots
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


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
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BorelK
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Mt n → (H →L[ℂ] H)}
namespace GlobalTheory.HolDict.BorelK
theorem _root_.solution : (Formalism.REAL.Jm ε).det ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (Formalism.REAL.Jm_mul_self ε)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1
end GlobalTheory.HolDict.BorelK
