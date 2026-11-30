-- Prove2me | Theorems.hex_3b.hex_6f.Thm_Formalism_MainNotions_AlgebraicJets_ties_of_liftTie
-- name    : Formalism.MainNotions.AlgebraicJets.ties_of_liftTie
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:46:07.43128+00:00
-- url     : https://prove2.me/theorems/3b6f7e2f-fd77-533a-be45-d930120989c4
-- title:
--   Algebraic Jets: ties of lift Tie
-- statement:
--   The Algebraic Jets construction uses the ties of lift Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/AlgebraicJets.lean#L256-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/AlgebraicJets.lean#L256-L261

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_8a.hex_54.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlgebraicJets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.AlgebraicJets
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3

theorem Formalism.MainNotions.AlgebraicJets.ties_of_liftTie {D : D7} {T : Tor D} {e : FamE D} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)}
    {O : GL3Theta.LiftObj D C} {i : ℕ} (h : GL3Theta.liftTie D T e O i) (dg : D.what₂.Tau → ℕ) :
    (∀ c c', GL3Theta.IsKer D T e O.S (O.lat i c).1 (O.lat (i + 1) c').1 (O.Th i c c')) ∧ GL3Columns.liftTieH D O i dg := by sorry
