-- Prove2me | Theorems.hex_3d.hex_5b.Thm_PositivityTheory_HtPt_Rc_flagSub_succ
-- name    : PositivityTheory.HtPt.Rc.flagSub_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:55:45.292871+00:00
-- url     : https://prove2.me/theorems/3d5b6fe9-31a5-4b5a-b5ab-e83b10a01d34
-- title:
--   Rc: flag Sub succ
-- statement:
--   The Rc construction uses the flag Sub succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RcFlag.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RcFlag.lean#L35-L42

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_b8.hex_50.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RangeSubtypeEq
import Definitions.hex_dc.hex_bf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Invres
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
import Definitions.hex_f0.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RcFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {F : Type} [Field F]
variable {N Q : Type} [AddCommGroup N] [AddCommGroup Q] [Module F N] [Module F Q]

theorem PositivityTheory.HtPt.Rc.flagSub_succ {n : ℕ} (b : Module.Basis (Fin n) F N) (i : Fin n) :
    flagSub b ((i : ℕ) + 1) = Submodule.span F {b i} ⊔ flagSub b i := by sorry
