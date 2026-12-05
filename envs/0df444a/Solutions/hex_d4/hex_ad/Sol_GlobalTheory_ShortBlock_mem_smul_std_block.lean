-- Prove2me | solution 1 for GlobalTheory.ShortBlock.mem_smul_std_block
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:24:30.833505+00:00
-- url     : https://prove2.me/submissions/58e4903e-61d0-4e04-9efa-b1ea299735e4

import Mathlib
import Definitions.hex_68.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_BlockPolyLevelMove
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BlockHarmLevOfBlockHarm
import Definitions.hex_bd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLaws
import Definitions.hex_9b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaSumEqOfWitnessesCommonAlgebra
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_4c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ShortSeriesBlockProduct
import Theorems.hex_ee.hex_42.Thm_GlobalTheory_ShortBlock_mem_span_smul_iff
import Theorems.hex_c7.hex_6b.Thm_GlobalTheory_ShortLawsCompare_mem_std_block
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
open GlobalTheory GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] {n₁ n₂ : ℕ}
theorem solution (a : 𝓞 E) (v : Fin (n₁ + n₂) → E) :
    v ∈ Ideal.span {a} • stdLat E (n₁ + n₂) ↔ (fun j => v (Fin.castAdd n₂ j)) ∈ Ideal.span {a} • stdLat E n₁ ∧
      (fun j => v (Fin.natAdd n₁ j)) ∈ Ideal.span {a} • stdLat E n₂ := by
  simp only [mem_span_smul_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [GlobalTheory.ShortLawsCompare.mem_std_block] at hu
    exact ⟨⟨_, hu.1, rfl⟩, ⟨_, hu.2, rfl⟩⟩
  · rintro ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩⟩
    refine ⟨Fin.append u₁ u₂, ?_, ?_⟩
    · rw [GlobalTheory.ShortLawsCompare.mem_std_block]
      simpa [Fin.append_left, Fin.append_right] using And.intro hu₁ hu₂
    · funext j
      refine Fin.addCases (fun x => ?_) (fun y => ?_) j
      · have := congrFun h₁ x
        simpa [Fin.append_left] using this
      · have := congrFun h₂ y
        simpa [Fin.append_right] using this
