-- Prove2me | Theorems.hex_07.hex_b4.Thm_Formalism_MainNotions_N_KLift_subq_of_onto
-- name    : Formalism.MainNotions.N.KLift.subq_of_onto
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:45:18.421572+00:00
-- url     : https://prove2.me/theorems/07b413a3-9ab8-5d6c-96ce-e03109b34ebc
-- title:
--   KLift: subq of onto
-- statement:
--   The KLift construction uses the subq of onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean#L252-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean#L252-L262

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLift
open Formalism.MainNotions.N.KHf Formalism.WeaklyAdmissibleFiltrations Formalism.NG Module

theorem Formalism.MainNotions.N.KLift.subq_of_onto {LL : Type} [Field LL] {G : Type} [Group G] {V W : Type} [AddCommGroup V] [Module LL V]
    [AddCommGroup W] [Module LL W] {ρ : Representation LL G V} {ρ' : Representation LL G W}
    {ιx : Type} {k : ℕ} {Ms : ιx → G → Matrix (Fin k) (Fin k) LL} (f : V →ₗ[LL] W)
    (hf : Function.Surjective f) (heq : ∀ g v, f (ρ g v) = ρ' g (f v))
    (h : Formalism.MainNotions.N.IsSubquotOfSums ρ Ms) : Formalism.MainNotions.N.IsSubquotOfSums ρ' Ms := by sorry
