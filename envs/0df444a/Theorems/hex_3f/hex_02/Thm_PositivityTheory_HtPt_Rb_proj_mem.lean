-- Prove2me | Theorems.hex_3f.hex_02.Thm_PositivityTheory_HtPt_Rb_proj_mem
-- name    : PositivityTheory.HtPt.Rb.proj_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:42:44.939079+00:00
-- url     : https://prove2.me/theorems/3f029f1b-c205-4715-a430-590fff9fe251
-- title:
--   Rb: proj mem
-- statement:
--   The Rb construction uses the proj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbProj.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbProj.lean#L44-L48

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : Type} [AddCommGroup N] [Module F N]

theorem PositivityTheory.HtPt.Rb.proj_mem {w : R} (hw : algebraMap R C w = (Fintype.card Fˣ : C)⁻¹)
    (S : Submodule R (N → C)) (χ : MulChar F R) (g : N → C)
    (h : ∀ a : F, (fun x => g (a • x)) ∈ S) : proj χ g ∈ S := by sorry
