-- Prove2me | Theorems.hex_19.hex_7d.Thm_P2M_GlobalTheory_LFun_locL_segFam__57a2a41b3825
-- name    : P2M_GlobalTheory_LFun_locL_segFam__57a2a41b3825
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:22:22.586318+00:00
-- url     : https://prove2.me/theorems/197deb27-c0fa-5795-abf4-4f471e282043
-- title:
--   P2 M Global Theory LFun loc L seg Fam  57a2a41b3825: P2 M Global Theory LFun loc L seg Fam  57a2a41b3825
-- statement:
--   The P2 M Global Theory LFun loc L seg Fam  57a2a41b3825 construction uses the P2 M Global Theory LFun loc L seg Fam  57a2a41b3825 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L156-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L156-L164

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
variable {T : Set (HeightOneSpectrum (𝓞 K))} {c c' : Fam K} {s : ℂ}

theorem P2M_GlobalTheory_LFun_locL_segFam__57a2a41b3825 (z : HeightOneSpectrum (𝓞 K) → ℂˣ) (t : ℕ) (w : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    locL (segFam z t) w s = ∏ i ∈ Finset.range t, locL (fun u => {z u}) w (s + ((t : ℂ) - 1) / 2 - i) := by sorry

alias «GlobalTheory».«LFun».«locL_segFam'» := P2M_GlobalTheory_LFun_locL_segFam__57a2a41b3825
