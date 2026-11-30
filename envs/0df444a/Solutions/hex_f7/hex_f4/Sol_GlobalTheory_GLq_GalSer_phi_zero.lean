-- Prove2me | solution 1 for GlobalTheory.GLq.GalSer.phi_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:44:27.130911+00:00
-- url     : https://prove2.me/submissions/80e1c26c-f0d0-447b-b56e-ad8efa3e35ed

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_70.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharactersStatement
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi
import Theorems.hex_d2.hex_27.Thm_GlobalTheory_GLq_GalSer_teich_zero
import Theorems.hex_d0.hex_4a.Thm_GlobalTheory_GLq_GalSer_teich_injective
import Theorems.hex_b0.hex_a2.Thm_GlobalTheory_GLq_GalSer_teich_phi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GalSer
open Formalism.CyclotomicNorms
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.GalSer
theorem _root_.solution (L : LabelDatum g) (τ : ℂ ≃+* ℂ) : phi L τ 0 = 0 :=
  teich_injective L (by rw [teich_phi, teich_zero, map_zero])
end GlobalTheory.GLq.GalSer
