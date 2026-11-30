-- Prove2me | Theorems.hex_36.hex_55.Thm_GlobalTheory_LFun_locL_heckeFam
-- name    : GlobalTheory.LFun.locL_heckeFam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:21:22.510929+00:00
-- url     : https://prove2.me/theorems/3655b4f0-3fd9-4b46-9065-c2fabb6aa3ae
-- title:
--   LFun: loc L hecke Fam
-- statement:
--   The LFun construction uses the loc L hecke Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L308-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L308-L311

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
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.LFun.locL_heckeFam (χ : HChar K) (w : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    locL (heckeFam χ) w s = GlobalTheory.CMVal.eulerFactor χ s w := by sorry
