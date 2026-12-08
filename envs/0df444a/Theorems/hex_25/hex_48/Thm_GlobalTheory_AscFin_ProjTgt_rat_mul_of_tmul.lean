-- Prove2me | Theorems.hex_25.hex_48.Thm_GlobalTheory_AscFin_ProjTgt_rat_mul_of_tmul
-- name    : GlobalTheory.AscFin.ProjTgt.rat_mul_of_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:59:15.252894+00:00
-- url     : https://prove2.me/theorems/25483039-e351-58ef-ae5d-8010e60704ec
-- title:
--   Proj Tgt: rat mul of tmul
-- statement:
--   The Proj Tgt construction uses the rat mul of tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittTargetProjections.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittTargetProjections.lean#L17-L25

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_2b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowStableWittTargetProjections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.ProjTgt
variable {D : D7}

theorem GlobalTheory.AscFin.ProjTgt.rat_mul_of_tmul {m n : ℕ} (M : Matrix (Fin m) (Fin m) D.host.E) (α : AF D.host.F)
    (x : Matrix (Fin m) (Fin n) D.host.E) :
    HMul.hMul (α := Mx D m m) (β := Mx D m n) (rat M) (Matrix.of fun i j => α ⊗ₜ[D.host.F] x i j) =
      Matrix.of fun i j => α ⊗ₜ[D.host.F] (M * x) i j := by sorry
