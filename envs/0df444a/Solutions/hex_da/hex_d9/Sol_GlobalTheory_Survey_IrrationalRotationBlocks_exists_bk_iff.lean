-- Prove2me | solution 1 for GlobalTheory.Survey.IrrationalRotationBlocks.exists_bk_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:19:55.956023+00:00
-- url     : https://prove2.me/submissions/2bbeef02-b77e-4919-92cf-eab22d573e8b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7b.hex_b8.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_IrrationalRotationBk
import Theorems.hex_cc.hex_9d.Thm_GlobalTheory_Survey_IrrationalRotationBlocks_buRational_withBk
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.IrrationalRotationBlocks
open Formalism.BasicNotions NumberField
namespace GlobalTheory.Survey.IrrationalRotationBlocks
theorem _root_.solution (D : D7) : (∃ B, (withBk D B).BuRational) ↔ ValuesRational D := by
  constructor
  · rintro ⟨B, hB⟩ u φ x
    exact ⟨_, ((buRational_withBk D B).1 hB u φ x).symm⟩
  · intro h
    choose b hb using h
    have inj := D.what₂.embLL.injective
    refine ⟨fun u => LinearMap.mk₂ D.what₂.LL (b u) ?_ ?_ ?_ ?_, fun u φ x => (hb u φ x).symm⟩
    · intro a a' x
      apply inj
      rw [map_add, hb, hb, hb, map_add, (D.Bu_linL u _).map_add]
    · intro c a x
      apply inj
      rw [smul_eq_mul, map_mul, hb, hb, map_smulₛₗ, (D.Bu_linL u _).map_smul, smul_eq_mul]
    · intro a x x'
      apply inj
      rw [map_add, hb, hb, hb, map_add, (D.Bu_linR u _).map_add]
    · intro c a x
      apply inj
      rw [smul_eq_mul, map_mul, hb, hb, map_smulₛₗ, (D.Bu_linR u _).map_smul, smul_eq_mul]
end GlobalTheory.Survey.IrrationalRotationBlocks
