-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.SpSummand.N_eq_zero_of_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:32:58.119959+00:00
-- url     : https://prove2.me/submissions/3f3920d9-95eb-41b2-9e3b-0bc0c4491cb6

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BijectiveOfIntertwining
import Definitions.hex_5c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemOfLpCharLpSpEqSumList
import Theorems.hex_cd.hex_b2.Thm_GlobalTheory_WeilDeligne_SpSummand_stable_eq_bot_or_top
import Theorems.hex_31.hex_b0.Thm_GlobalTheory_WeilDeligne_SpSummand_exists_ne_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
variable {V U U' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [AddCommGroup U'] [Module ℂ U'] [FiniteDimensional ℂ U']
namespace GlobalTheory.WeilDeligne.SpSummand
theorem _root_.solution (a : WDRep h V) (ha : a.ρ.IsIrreducible) : a.N = 0 := by
  have hq : ((normV w : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (one_lt_normV w).ne_bot
  rcases stable_eq_bot_or_top ha (LinearMap.ker a.N) (fun σ v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      have := a.comm_apply σ v
      rw [hv, map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (zpow_ne_zero _ hq)) with h0 | h0
  · exfalso
    obtain ⟨r, hr⟩ := a.nilpotent
    obtain ⟨v, hv⟩ := exists_ne_zero ha
    have hi : Function.Injective (a.N ^ r) := by
      rw [Module.End.coe_pow]
      exact (LinearMap.ker_eq_bot.1 h0).iterate r
    apply hv
    apply hi
    rw [hr, map_zero, LinearMap.zero_apply]
  · exact LinearMap.ker_eq_top.1 h0
end GlobalTheory.WeilDeligne.SpSummand
