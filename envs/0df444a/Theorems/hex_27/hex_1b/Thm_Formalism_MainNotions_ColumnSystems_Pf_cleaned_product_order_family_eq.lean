-- Prove2me | Theorems.hex_27.hex_1b.Thm_Formalism_MainNotions_ColumnSystems_Pf_cleaned_product_order_family_eq
-- name    : Formalism.MainNotions.ColumnSystems.Pf.cleaned_product_order_family_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:58:59.116631+00:00
-- url     : https://prove2.me/theorems/271b50d4-c078-5103-9f2d-800ba2a84439
-- title:
--   Pf: cleaned product order family eq
-- statement:
--   The Pf construction uses the cleaned product order family eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RigFactorWeightedHomogeneousLetter.lean#L83-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RigFactorWeightedHomogeneousLetter.lean#L83-L123

import Definitions.hex_29.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnWordMemPolynomialsOfDegree
import Definitions.hex_50.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RigFactorWeightedHomogeneousLetter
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
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {β : GlobalTheory X} {L : LvDat C0 CE1 CE2 mu X β}
  {G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)}
variable (S : UniformizedDVR X.p O) (hS : S.SqP) (hD : D1num X) (h2 : 2 ≤ numSeg X.TT)
  (hβ : ∀ j, BLk C0 Cde CE1 CE2 X E j (β j))
  (Cs : ∀ j, ColSys C0 CE1 CE2 X O S.w mu β L j (G j)) (hG0 : ∀ j, G j ≠ 0) (j0 : Fin (numSeg X.TT)) (Std : MonH X)
  (hStd : (monomial Std (1 : KK O) : RHH O X) = ∏ j, L.stdPoly O j)
  (stdEq : Std = rig L (fun j => (Cs j).a0) j0 +
      ((∑ j, ∑ a, (Cs j).pl a) + ∑ a, multMk X β a • aMk C0 CE1 CE2 X a))
include hS hD h2 hG0 hStd stdEq

theorem Formalism.MainNotions.ColumnSystems.Pf.cleaned_product_order_family_eq (g' : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n')) (hg' : IsGLW g')
    (hne : ratPlane X.p X.n' 1 g' ≠ ratPlane X.p X.n' 1 1) :
    InWjRg X.p X.n' O S.w 1 (hhLetters X.TT) g'
      (l2sR O L (fun j => (Cs j).a0) j0 * ((∏ j, ∏ a, (Cs j).fC a) *
      ((∏ j, ∏ i, (hTop O X (l2x C0 CE1 CE2 mu X β j i) ^ l2P C0 CE1 CE2 mu X β j i) ^ L.lv j i) *
        ∏ a, fMk O C0 CE1 CE2 X a ^ multMk X β a))) (ordFam C0 CE1 CE2 X β + X.c) := by sorry
