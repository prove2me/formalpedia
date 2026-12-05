-- Prove2me | solution 1 for GlobalTheory.SatBcInj.evJ_act
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:25:11.8978+00:00
-- url     : https://prove2.me/submissions/2b20412a-1cae-4313-b1bc-e828207155e8

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_e8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedBaseChangeEqOfSatakeEq
import Theorems.hex_f9.hex_fe.Thm_GlobalTheory_SatBcInj_coact_coinv
import Theorems.hex_c0.hex_ed.Thm_GlobalTheory_SatBcInj_coinv_coact
import Theorems.hex_4c.hex_5d.Thm_GlobalTheory_SatBcInj_monoJ_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatBcInj
open Formalism.UG GlobalTheory.InertThetaCompare GlobalTheory.LFun.Orbit Formalism.MainNotions.N
open GlobalTheory.IndefiniteRowSideFullHecke.InertPlaceSetting (labInd)
open GlobalTheory.LGrp (WeylConjU bcParam bcParam_of_weylConj)
variable {m : ℕ}
theorem solution {c : (Fin m → ℤ) →₀ ℂ} (hc : ∀ w a, c (coact w a) = c a) (w : Sgn m) (γ : Fin m → ℂ) :
    evJ c (actJ w γ) = evJ c γ := by
  unfold evJ
  simp only [monoJ_act]
  refine Finset.sum_nbij' (coact w) (coinv w) (fun a ha => ?_) (fun b hb => ?_) (fun a _ => coinv_coact w a)
    (fun b _ => coact_coinv w b) (fun a _ => by rw [hc])
  · rw [Finsupp.mem_support_iff, hc]; exact Finsupp.mem_support_iff.1 ha
  · rw [Finsupp.mem_support_iff, ← hc w, coact_coinv]; exact Finsupp.mem_support_iff.1 hb
