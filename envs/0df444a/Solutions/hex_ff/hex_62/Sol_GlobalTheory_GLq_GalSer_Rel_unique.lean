-- Prove2me | solution 1 for GlobalTheory.GLq.GalSer.Rel.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:50:25.795802+00:00
-- url     : https://prove2.me/submissions/c0f221a6-5f67-4362-b2f6-7480df57f90d

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_70.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharactersStatement
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi
import Theorems.hex_e0.hex_f8.Thm_GlobalTheory_GLq_GalSer_eq_of_rootsBar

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
namespace Rel
theorem _root_.solution {L : LabelDatum g} {τ : ℂ ≃+* ℂ} {f f' f'' : (ZMod g)[X]}
    (h1 : Rel L τ f f') (h2 : Rel L τ f f'') : f' = f'' :=
  eq_of_rootsBar h1.1 h2.1 (h1.2.trans h2.2.symm)
end Rel
end GlobalTheory.GLq.GalSer
