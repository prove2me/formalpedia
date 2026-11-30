-- Prove2me | Theorems.hex_1b.hex_d0.Thm_GlobalTheory_LFun_eulerFac_map_mul
-- name    : GlobalTheory.LFun.eulerFac_map_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:49:34.618819+00:00
-- url     : https://prove2.me/theorems/1bd05f07-13a7-560e-af1f-f92cda8b4c8a
-- title:
--   LFun: euler Fac map mul
-- statement:
--   The LFun construction uses the euler Fac map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L43-L48

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)

theorem GlobalTheory.LFun.eulerFac_map_mul (z : ℂˣ) (B : Multiset ℂˣ) (x : ℂ) :
    eulerFac (B.map (z * ·)) x = eulerFac B ((z : ℂ) * x) := by sorry
