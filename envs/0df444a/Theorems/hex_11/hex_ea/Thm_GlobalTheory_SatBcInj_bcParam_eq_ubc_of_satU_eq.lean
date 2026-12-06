-- Prove2me | Theorems.hex_11.hex_ea.Thm_GlobalTheory_SatBcInj_bcParam_eq_ubc_of_satU_eq
-- name    : GlobalTheory.SatBcInj.bcParam_eq_ubc_of_satU_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:49:52.52421+00:00
-- url     : https://prove2.me/theorems/11ea5952-fe71-543d-adae-63a653e2e35e
-- title:
--   Sat Bc Inj: bc Param eq ubc of sat U eq
-- statement:
--   The Sat Bc Inj construction uses the bc Param eq ubc of sat U eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnramifiedBaseChangeEqOfSatakeEq.lean#L182-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnramifiedBaseChangeEqOfSatakeEq.lean#L182-L200

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_e8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedBaseChangeEqOfSatakeEq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n q : ℕ} {ϖ : L}
  [CompleteSpace L]

theorem GlobalTheory.SatBcInj.bcParam_eq_ubc_of_satU_eq : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L]
    (ϖ : L) (σ : L →+* L) (q n : ℕ), Formalism.UG.IsUnramInv ϖ σ q → ∀ (α : Fin (n / 2) → ℂˣ) (α₀ : Fin (n / 2) → ℂ),
    (∀ (d : Fin n → ℤ) (t : Formalism.UG.GU σ n), Antitone d → t.1.1 = Matrix.diagonal (fun i => ϖ ^ d i) →
      Formalism.UG.SatU ϖ q (Formalism.UG.dosetInd ℂ (Formalism.UG.KU σ n) t) (fun i => (α i : ℂ)) =
        Formalism.UG.SatU ϖ q (Formalism.UG.dosetInd ℂ (Formalism.UG.KU σ n) t) α₀) →
    (GlobalTheory.LGrp.bcParam n α).map (fun a : ℂˣ => (a : ℂ)) = ubc n (Finset.univ.val.map α₀) := by sorry
