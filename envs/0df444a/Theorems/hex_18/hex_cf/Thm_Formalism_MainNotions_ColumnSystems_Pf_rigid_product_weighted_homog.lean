-- Prove2me | Theorems.hex_18.hex_cf.Thm_Formalism_MainNotions_ColumnSystems_Pf_rigid_product_weighted_homog
-- name    : Formalism.MainNotions.ColumnSystems.Pf.rigid_product_weighted_homog
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:08:06.559701+00:00
-- url     : https://prove2.me/theorems/18cfcb4a-99aa-5ba7-88cf-561b4c182ec1
-- title:
--   Pf: rigid product weighted homog
-- statement:
--   The Pf construction uses the rigid product weighted homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SymFamilyWordEqHeadMulMonomial.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SymFamilyWordEqHeadMulMonomial.lean#L36-L43

import Definitions.hex_4f.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialWeightedHomogeneous
import Definitions.hex_b7.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SymFamilyWordEqHeadMulMonomial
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
variable {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O] {β : GlobalTheory X}

theorem Formalism.MainNotions.ColumnSystems.Pf.rigid_product_weighted_homog (L : LvDat C0 CE1 CE2 mu X β) (a0 : Fin (numSeg X.TT) → ℕ) (j0 : Fin (numSeg X.TT))
    (ω : VarH X → ℕ) (e : X.TT → ℕ) (he : ∀ x, IsWeightedHomogeneous ω (hTop O X x) (e x)) :
    IsWeightedHomogeneous ω (l2sR O L a0 j0) ((∑ j, L.jp j * e (topEnd X j)) + Finsupp.weight ω (rig L a0 j0)) := by sorry
