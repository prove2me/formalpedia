-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.column_product_eq_monomial_mul_ioD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:02:31.144475+00:00
-- url     : https://prove2.me/submissions/0aad8c90-552d-49a1-a321-c7cc6655a66a

import Definitions.hex_b7.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SymFamilyWordEqHeadMulMonomial
import Definitions.hex_29.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnWordMemPolynomialsOfDegree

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
attribute [local instance] ColSys.fin
variable {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {w : O} {β : GlobalTheory X} {L : LvDat C0 CE1 CE2 mu X β}
  {G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (Cs : ∀ j, ColSys C0 CE1 CE2 X O w mu β L j (G j)) (j : Fin (numSeg X.TT)) :
    ∏ a, l2sC Cs j a = monomial (∑ a, (Cs j).pl a) 1 *
      ioD O C0 CE1 CE2 mu X β j (rename (chainEmb _ X.m _) (G j)) := by
  unfold l2sC
  rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod, (Cs j).Kprod, MvPolynomial.monomial_sum_one]
end Formalism.MainNotions.ColumnSystems.Pf
