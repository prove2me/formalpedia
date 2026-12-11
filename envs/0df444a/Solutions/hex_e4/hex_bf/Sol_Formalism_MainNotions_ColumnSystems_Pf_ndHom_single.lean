-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ndHom_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T05:00:29.999162+00:00
-- url     : https://prove2.me/submissions/462ab996-9749-40af-afa9-a7caecf55b2b

import Definitions.hex_79.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_StdPolyEq
import Definitions.hex_f6.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopOddNeEndAny
import Definitions.hex_92.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProdTensor
import Definitions.hex_7d.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NdHomSingle
import Theorems.hex_4a.hex_23.Thm_Formalism_MainNotions_LemmaBAlt_degUS_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (v : VarH X) (n : ℕ) : ndHom X (Finsupp.single v n) = n * wN X v := by
  rw [← Finsupp.smul_single_one, map_nsmul, smul_eq_mul]
  congr 1
  show degUS (hhLetters X.TT) 1 (Finsupp.single v 1) = wN X v
  rw [Formalism.MainNotions.LemmaBAlt.degUS_single]
  rfl
end Formalism.MainNotions.ColumnSystems.Pf
