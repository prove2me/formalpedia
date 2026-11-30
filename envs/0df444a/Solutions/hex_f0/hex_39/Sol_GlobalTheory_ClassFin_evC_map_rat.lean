-- Prove2me | solution 1 for GlobalTheory.ClassFin.evC_map_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:07:27.114655+00:00
-- url     : https://prove2.me/submissions/eee99fe2-a54a-49a0-a0a9-cdd270e26ca9

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_31.hex_52.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GaloisStableSubmoduleLeSpanRationalStatement
import Definitions.hex_e8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemSpanRatPolysVanishingOfAutStable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin
namespace GlobalTheory.ClassFin
theorem _root_.solution {ι : Type} (f : MvPolynomial (ι × ι) ℚ) (g : Matrix ι ι ℂ) :
    evC (MvPolynomial.map (algebraMap ℚ ℂ) f) g = ev f g := by
  unfold evC ev
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
end GlobalTheory.ClassFin
