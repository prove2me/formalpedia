-- Prove2me | solution 1 for GlobalTheory.Cut.Cob.length_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:19:27.592012+00:00
-- url     : https://prove2.me/submissions/f3f2e520-a3fd-4047-ae0d-7f2f545a1155

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MatKOSmulOne
import Definitions.hex_76.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCoboundariesAmongBlockCocyclesLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.Cob
namespace GlobalTheory.Cut.Cob
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] (a : O) :
    Module.length O (O ⧸ Ideal.span {a * a}) ≤ 2 * Module.length O (O ⧸ Ideal.span {a}) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [mul_zero, two_mul]
    exact le_self_add
  · rw [two_mul]
    exact (Ring.ord_mul O (mem_nonZeroDivisors_of_ne_zero ha)).le
end GlobalTheory.Cut.Cob
