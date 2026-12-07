-- Prove2me | Theorems.hex_43.hex_99.Thm_P2M_GlobalTheory_AscFin_SplitVac_isHalf_mul_left__1c97b958452a
-- name    : P2M_GlobalTheory_AscFin_SplitVac_isHalf_mul_left__1c97b958452a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:55:47.394222+00:00
-- url     : https://prove2.me/theorems/43990de5-3166-5faa-b9e2-b395e146e3af
-- title:
--   P2 M Global Theory Asc Fin Split Vac is Half mul left  1c97b958452a: P2 M Global Theory Asc Fin Split Vac is Half mul left  1c97b958452a
-- statement:
--   The P2 M Global Theory Asc Fin Split Vac is Half mul left  1c97b958452a construction uses the P2 M Global Theory Asc Fin Split Vac is Half mul left  1c97b958452a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubleMixedModelSupportedClassSubsetSplitLattice.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubleMixedModelSupportedClassSubsetSplitLattice.lean#L50-L52

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_41.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleMixedModelSupportedClassSubsetSplitLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.SplitVac
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {m n k : ℕ} {e : AE D}

theorem P2M_GlobalTheory_AscFin_SplitVac_isHalf_mul_left__1c97b958452a (M : Mx D k m) {x : Mx D m n} (hx : IsHalf e x) : IsHalf e (M * x) := by sorry

alias «GlobalTheory».«AscFin».«SplitVac».«isHalf_mul_left'» := P2M_GlobalTheory_AscFin_SplitVac_isHalf_mul_left__1c97b958452a
