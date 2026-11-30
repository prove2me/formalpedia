-- Prove2me | Theorems.hex_01.hex_23.Thm_P2M_GlobalTheory_WeilDeligne_SpSummand_sp___apply_beb95a2ad8bf
-- name    : P2M_GlobalTheory_WeilDeligne_SpSummand_sp___apply_beb95a2ad8bf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:10:01.351228+00:00
-- url     : https://prove2.me/theorems/01237fa2-59dc-5979-b97e-0093cecde23d
-- title:
--   P2 M Global Theory Weil Deligne Sp Summand sp   apply beb95a2ad8bf: P2 M Global Theory Weil Deligne Sp Summand sp   apply beb95a2ad8bf
-- statement:
--   The P2 M Global Theory Weil Deligne Sp Summand sp   apply beb95a2ad8bf construction uses the P2 M Global Theory Weil Deligne Sp Summand sp   apply beb95a2ad8bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemOfLpCharLpSpEqSumList.lean#L230-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemOfLpCharLpSpEqSumList.lean#L230-L232

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BijectiveOfIntertwining
import Definitions.hex_5c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemOfLpCharLpSpEqSumList
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.SpSummand
open TensorProduct Module
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']

theorem P2M_GlobalTheory_WeilDeligne_SpSummand_sp___apply_beb95a2ad8bf (n : ℕ) (σ : Weil h) (y : Fin n → ℂ) (i : Fin n) :
    (WDRep.sp h n).ρ σ y i = (WDRep.spEig w n i : ℂ) ^ deg σ * y i := by sorry

alias «GlobalTheory».«WeilDeligne».«SpSummand».«sp_ρ_apply» := P2M_GlobalTheory_WeilDeligne_SpSummand_sp___apply_beb95a2ad8bf
