-- Prove2me | Theorems.hex_1b.hex_23.Thm_GlobalTheory_SatBcInj_ne_zero_of_symJ
-- name    : GlobalTheory.SatBcInj.ne_zero_of_symJ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:51:46.100997+00:00
-- url     : https://prove2.me/theorems/1b23ec0e-c60a-58ae-bc0d-edce00efb6af
-- title:
--   Sat Bc Inj: ne zero of sym J
-- statement:
--   The Sat Bc Inj construction uses the ne zero of sym J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnramifiedBaseChangeEqOfSatakeEq.lean#L99-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnramifiedBaseChangeEqOfSatakeEq.lean#L99-L117

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_e8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedBaseChangeEqOfSatakeEq
import Theorems.hex_46.hex_0e.Thm_GlobalTheory_LGrp_bcParam_of_weylConj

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

theorem GlobalTheory.SatBcInj.ne_zero_of_symJ (α : Fin m → ℂˣ) (α₀ : Fin m → ℂ) (i₀ : Fin m)
    (h : ∀ k : ℕ, symJ (Pi.single i₀ (k : ℤ)) α₀ = symJ (Pi.single i₀ (k : ℤ)) fun j => (α j : ℂ)) (i : Fin m) :
    α₀ i ≠ 0 := by sorry
