-- Prove2me | solution 1 for GlobalTheory.ShortBlock.blockPoly_mem_harmL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:33:44.006495+00:00
-- url     : https://prove2.me/submissions/fa2b0381-feba-47fc-9ab5-8ce1a06828b3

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
import Theorems.hex_b8.hex_03.Thm_GlobalTheory_ShortBlock_mul_mem_HHa
import Theorems.hex_dc.hex_7b.Thm_GlobalTheory_ShortBlock_rename_mem_symO
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem solution {n₁ n₂ : ℕ} {Λ₁ : GenLat E n₁} {Λ₂ : GenLat E n₂} {a₁ a₂ : (E →+* ℂ) × ℕ → ℕ}
    {P₁ : MvPolynomial (LtN Dw n₁) c.F} {P₂ : MvPolynomial (LtN Dw n₂) c.F}
    (h₁ : P₁ ∈ harmL c Λ₁ a₁) (h₂ : P₂ ∈ harmL c Λ₂ a₂) :
    BlockLatticeAdmissibility.blockPoly P₁ P₂ ∈ harmL c (BlockLatticeAdmissibility.blockLat Λ₁ Λ₂) (a₁ + a₂) := by
  refine ⟨mul_mem_HHa _ _ h₁.1 h₂.1, ?_⟩
  unfold BlockLatticeAdmissibility.blockPoly
  apply mul_mem
  · refine rename_mem_symO (Fin.castAdd n₂) Λ₁ _ ?_ h₁.2
    intro b hb
    refine ⟨Fin.append b 0, ?_, ?_⟩
    · unfold BlockLatticeAdmissibility.blockLat
      refine Submodule.mem_inf.2 ⟨?_, ?_⟩
      · rw [Submodule.mem_comap]
        convert hb using 1
        funext j
        simp [LinearMap.funLeft_apply, Fin.append_left]
      · rw [Submodule.mem_comap]
        convert Λ₂.La.zero_mem using 1
        funext j
        simp [LinearMap.funLeft_apply, Fin.append_right]
    · intro σ i
      unfold letB
      simp only [map_sum, map_mul, rename_C, rename_X]
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, col]
  · refine rename_mem_symO (Fin.natAdd n₁) Λ₂ _ ?_ h₂.2
    intro b hb
    refine ⟨Fin.append 0 b, ?_, ?_⟩
    · unfold BlockLatticeAdmissibility.blockLat
      refine Submodule.mem_inf.2 ⟨?_, ?_⟩
      · rw [Submodule.mem_comap]
        convert Λ₁.La.zero_mem using 1
        funext j
        simp [LinearMap.funLeft_apply, Fin.append_left]
      · rw [Submodule.mem_comap]
        convert hb using 1
        funext j
        simp [LinearMap.funLeft_apply, Fin.append_right]
    · intro σ i
      unfold letB
      simp only [map_sum, map_mul, rename_C, rename_X]
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, col]
