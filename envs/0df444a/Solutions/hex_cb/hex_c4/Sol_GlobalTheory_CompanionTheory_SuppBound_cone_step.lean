-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuppBound.cone_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:01:28.264912+00:00
-- url     : https://prove2.me/submissions/c6ca65ba-bf55-45b4-a7b9-a4999aab049b

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose
import Theorems.hex_9d.hex_c1.Thm_GlobalTheory_CompanionTheory_SuppBound_psd_rsmul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.SuppBound
theorem _root_.solution {P Q c : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) {s M K₀ T' : ℝ}
    (hT : (T' • P - 1).PosSemidef) (hc : c = s • P + (1 - s) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (h1 : (M • Q - c).PosSemidef) (h2 : (M • c - Q).PosSemidef) (h3 : (1 - s) * T' ≤ K₀)
    (hs : 1 / 2 ≤ s) (hs1 : s ≤ 1) (hM : 1 ≤ M) (hK : 0 ≤ K₀) :
    ((M * (2 + K₀)) • Q - P).PosSemidef ∧ ((M * (2 + K₀)) • P - Q).PosSemidef := by
  subst hc
  constructor
  · have hA := (((psd_rsmul h1 (t := 2) (by norm_num)).add
      (psd_rsmul (psd_rsmul Matrix.PosSemidef.one (t := 1 - s) (by linarith)) (t := 2) (by norm_num))).add
      (psd_rsmul hP (t := 2 * s - 1) (by linarith))).add (psd_rsmul hQ (t := M * K₀) (by positivity))
    convert hA using 1
    module
  · have hB := (((h2.add (psd_rsmul hT (t := M * (1 - s)) (mul_nonneg (by linarith) (by linarith)))).add
      (psd_rsmul hP (t := M * (K₀ - (1 - s) * T')) (mul_nonneg (by linarith) (by linarith)))).add
      (psd_rsmul hP (t := M * (2 - s)) (mul_nonneg (by linarith) (by linarith))))
    convert hB using 1
    module
end GlobalTheory.CompanionTheory.SuppBound
