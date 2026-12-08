-- Prove2me | solution 1 for GlobalTheory.T.exists_ne_zero_vacuum_besselLineLattice_rankZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:13:12.423702+00:00
-- url     : https://prove2.me/submissions/8195ea6e-22d5-472f-a769-a12f63b20ac0

import Mathlib
import Definitions.hex_fe.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroVacuumBesselLineLatticeRankZero
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroVacuumBesselLineLatticeRankZeroStatement
import Theorems.hex_51.hex_f7.Thm_GlobalTheory_AscFin_LineZero_exists_vacG_lineLat_zero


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : OnStd fun {D} _ _ _ {G} W F => ∃ Φ₀, VacG W.ψ _ _ (lineLat F 0) Φ₀ ∧ Φ₀ ≠ 0 := by
  first | exact @GlobalTheory.AscFin.LineZero.exists_vacG_lineLat_zero | exact GlobalTheory.AscFin.LineZero.exists_vacG_lineLat_zero | (intros; apply GlobalTheory.AscFin.LineZero.exists_vacG_lineLat_zero <;> assumption)
end _root_.GlobalTheory.T
