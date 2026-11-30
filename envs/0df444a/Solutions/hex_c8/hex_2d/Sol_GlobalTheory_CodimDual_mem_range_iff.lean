-- Prove2me | solution 1 for GlobalTheory.CodimDual.mem_range_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:53:40.438586+00:00
-- url     : https://prove2.me/submissions/fd1b3061-de82-41ba-91c4-7a806bbe868a

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_0a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemLocalizationIffForallPrime
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm



set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.CodimDual
namespace GlobalTheory.CodimDual
theorem _root_.solution {A F A' : Type} [CommRing A] [CommRing A'] [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra A A'] [Algebra A' F] [IsScalarTower A A' F] (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime A' p] (x : F) :
    x ∈ (algebraMap A' F).range ↔ ∃ r c : A, r ∉ p ∧ algebraMap A F r * x = algebraMap A F c := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨⟨c, r⟩, h⟩ := IsLocalization.surj p.primeCompl y
    refine ⟨r, c, r.2, ?_⟩
    have e := congrArg (algebraMap A' F) h
    simp only [map_mul, ← IsScalarTower.algebraMap_apply] at e
    rw [mul_comm, e]
  · rintro ⟨r, c, hr, h⟩
    obtain ⟨v, hv⟩ := (IsLocalization.map_units A' (⟨r, hr⟩ : p.primeCompl)).exists_left_inv
    refine ⟨v * algebraMap A A' c, ?_⟩
    have e := congrArg (algebraMap A' F) hv
    simp only [map_mul, map_one, ← IsScalarTower.algebraMap_apply] at e ⊢
    linear_combination (-algebraMap A' F v) * h + x * e
end GlobalTheory.CodimDual
