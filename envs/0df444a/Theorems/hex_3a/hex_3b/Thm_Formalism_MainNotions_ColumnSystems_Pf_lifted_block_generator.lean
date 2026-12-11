-- Prove2me | Theorems.hex_3a.hex_3b.Thm_Formalism_MainNotions_ColumnSystems_Pf_lifted_block_generator
-- name    : Formalism.MainNotions.ColumnSystems.Pf.lifted_block_generator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:06:51.48849+00:00
-- url     : https://prove2.me/theorems/3a3b784e-546a-5070-8298-34b4ef366b1a
-- title:
--   Pf: lifted block generator
-- statement:
--   The Pf construction uses the lifted block generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SymFamilyWordEqHeadMulMonomial.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SymFamilyWordEqHeadMulMonomial.lean#L25-L27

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

theorem Formalism.MainNotions.ColumnSystems.Pf.lifted_block_generator (j : Fin (numSeg X.TT)) (i : Fin (BDk C0 CE1 CE2 mu X β j).T.t) :
    ioD O C0 CE1 CE2 mu X β j ((BDk C0 CE1 CE2 mu X β j).Ehat O (r := X.m) i) =
      EhatT O X (l2x C0 CE1 CE2 mu X β j i) (l2P C0 CE1 CE2 mu X β j i) := by sorry
