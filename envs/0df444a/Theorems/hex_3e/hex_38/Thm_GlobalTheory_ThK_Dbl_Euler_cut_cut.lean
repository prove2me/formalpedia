-- Prove2me | Theorems.hex_3e.hex_38.Thm_GlobalTheory_ThK_Dbl_Euler_cut_cut
-- name    : GlobalTheory.ThK.Dbl.Euler.cut_cut
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:41:38.709734+00:00
-- url     : https://prove2.me/theorems/3e380dda-3799-511c-ae67-e0d720c1cdb7
-- title:
--   Euler: cut cut
-- statement:
--   The Euler construction uses the cut cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/EulerProd.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/EulerProd.lean#L38-L39

import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_7c.hex_c5.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerA
import Definitions.hex_e3.hex_0f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerB
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {S R k : Type} [CommRing S] [CommRing R] [Algebra S R] [Fintype k] [DecidableEq k] {e : S}

theorem GlobalTheory.ThK.Dbl.Euler.cut_cut (he : e * e = e) (A : Matrix k k R) : cut e (cut e A) = cut e A := by sorry
