-- Prove2me | solution 1 for GlobalTheory.DetIdeal.mem_map_conjI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:40:56.087681+00:00
-- url     : https://prove2.me/submissions/f6927a65-e16a-4e79-9402-988be6962ae8

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_e4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetIdealSelfDualLatticeAndInterStandard
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetIdeal
open NumberField Formalism.L2.Pj GlobalTheory.BetaEx
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E]
namespace GlobalTheory.DetIdeal
theorem _root_.solution (J : Ideal (𝓞 E)) (x : E) :
    x ∈ Submodule.map (Algebra.linearMap (𝓞 E) E) (GlobalTheory.SW.conjI J) ↔
      IsCMField.complexConj E x ∈ Submodule.map (Algebra.linearMap (𝓞 E) E) J := by
  have hc : ∀ a : 𝓞 E, a ∈ GlobalTheory.SW.conjI J ↔ IsCMField.ringOfIntegersComplexConj E a ∈ J := by
    intro a
    constructor
    · intro ha
      have : GlobalTheory.SW.conjI J ≤ J.comap (IsCMField.ringOfIntegersComplexConj E) := by
        refine Ideal.span_le.2 ?_
        rintro a ⟨b, hb, e⟩
        have : IsCMField.ringOfIntegersComplexConj E a = b := RingOfIntegers.ext (by
          rw [IsCMField.coe_ringOfIntegersComplexConj, e]
          exact IsCMField.complexConj_apply_apply E _)
        change IsCMField.ringOfIntegersComplexConj E a ∈ J
        rwa [this]
      exact this ha
    · intro ha
      refine Ideal.subset_span ⟨_, ha, ?_⟩
      rw [IsCMField.coe_ringOfIntegersComplexConj]
      exact (IsCMField.complexConj_apply_apply E _).symm
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, (hc a).1 ha, IsCMField.coe_ringOfIntegersComplexConj E a⟩
  · rintro ⟨b, hb, e⟩
    have e' : ((IsCMField.ringOfIntegersComplexConj E b : 𝓞 E) : E) = x := by
      rw [IsCMField.coe_ringOfIntegersComplexConj]
      change IsCMField.complexConj E (Algebra.linearMap (𝓞 E) E b) = _
      rw [e, IsCMField.complexConj_apply_apply]
    refine ⟨IsCMField.ringOfIntegersComplexConj E b, Ideal.subset_span ⟨b, hb, ?_⟩, e'⟩
    exact IsCMField.coe_ringOfIntegersComplexConj E b
end GlobalTheory.DetIdeal
