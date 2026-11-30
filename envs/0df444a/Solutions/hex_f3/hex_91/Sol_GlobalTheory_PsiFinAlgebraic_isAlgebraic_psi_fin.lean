-- Prove2me | solution 1 for GlobalTheory.PsiFinAlgebraic.isAlgebraic_psi_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:47:51.817504+00:00
-- url     : https://prove2.me/submissions/f06348c8-5143-4a8c-9b79-f91a2f6cdb5a

import Mathlib
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAlgebraicStdCharHalfSymplecticRealPartZero
import Theorems.hex_92.hex_d1.Thm_GlobalTheory_PsiFinAlgebraic_exists_pow_psi_fin_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PsiFinAlgebraic
namespace GlobalTheory.PsiFinAlgebraic
theorem _root_.solution {F : Type} [Field F] [NumberField F] {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ)
    (y : Af F) : IsAlgebraic ℚ (ψ (pairA F 0 y)) := by
  obtain ⟨M, hM, h⟩ := exists_pow_psi_fin_eq_one hψ y
  refine IsAlgebraic.of_pow hM ?_
  rw [h]
  exact isAlgebraic_one
end GlobalTheory.PsiFinAlgebraic
