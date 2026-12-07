-- Prove2me | Theorems.hex_0c.hex_dd.Thm_GlobalTheory_AscFin_SplitVac_symplOH_half
-- name    : GlobalTheory.AscFin.SplitVac.symplOH_half
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:55:06.260498+00:00
-- url     : https://prove2.me/theorems/0cdd9920-6e78-5ee3-aed4-a1aa4369a2ce
-- title:
--   Split Vac: sympl OH half
-- statement:
--   The Split Vac construction uses the sympl OH half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubleMixedModelSupportedClassSubsetSplitLattice.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubleMixedModelSupportedClassSubsetSplitLattice.lean#L54-L63

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_41.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleMixedModelSupportedClassSubsetSplitLattice
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem GlobalTheory.AscFin.SplitVac.symplOH_half (he : e * cA D e = 0) {x y : WO S T} (hx : IsHalf e x) (hy : IsHalf e y) :
    symplOH S T x y = 0 := by sorry
