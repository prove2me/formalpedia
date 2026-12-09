-- Prove2me | solution 1 for GlobalTheory.SrcHalfOne.piW_cA_plcC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:42:25.110235+00:00
-- url     : https://prove2.me/submissions/0a8b6436-8157-4039-973a-ae586b4606ef

import Mathlib
import Definitions.hex_f0.hex_05.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PositionOneOfUnique
import Definitions.hex_10.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianActionColumnBase
import Theorems.hex_1b.hex_4d.Thm_P2M_GlobalTheory_SrcHalfOne_cA_cA__bd264f69adb8
import Theorems.hex_07.hex_cf.Thm_GlobalTheory_SrcHalfOne_cA_alg
import Theorems.hex_2d.hex_45.Thm_GlobalTheory_SrcHalfOne_piW_idem
import Theorems.hex_be.hex_0e.Thm_GlobalTheory_SrcHalfOne_piW_alg
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil GlobalTheory.LocFrame
open GlobalTheory.EmbChart (idem)
open GlobalTheory.StepData (LatFrame)
open GlobalTheory.RootEx (colE rowE)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (schT schM)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SrcHalfOne
open GlobalTheory.EmbChart (tensAt atPlace)
open GlobalTheory.AdelicU (splitProj compFin isCMExt_host)
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
variable (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v)
namespace GlobalTheory.SrcHalfOne
theorem _root_.solution (y) : piW τ (cA D (plcC τ y)) = y := by
  rw [plcC, map_mul, cA_cA', cA_alg, map_mul, piW_idem, piW_alg, one_mul]
end GlobalTheory.SrcHalfOne
