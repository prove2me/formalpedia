-- Prove2me | solution 1 for GlobalTheory.ShortBlock.sum_blockPoly
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:12:40.96585+00:00
-- url     : https://prove2.me/submissions/3f6f3c27-bb88-48c4-9ab1-63bf4e77f01c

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
import Theorems.hex_24.hex_61.Thm_GlobalTheory_ShortBlock_block_apply_left
import Theorems.hex_60.hex_cd.Thm_GlobalTheory_ShortBlock_block_apply_right
import Theorems.hex_dc.hex_18.Thm_GlobalTheory_ShortBlock_pairing_mul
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
theorem solution {S : Type} [CommRing S] [Algebra c.F S] {n₁ n₂ : ℕ} {A : Type} (D : A → (Lt1 Dw →₀ ℕ) → S)
    (F₁ : Fin n₁ → A) (F₂ : Fin n₂ → A) (P₁ : MvPolynomial (LtN Dw n₁) c.F) (P₂ : MvPolynomial (LtN Dw n₂) c.F) :
    ∑ m ∈ (BlockLatticeAdmissibility.blockPoly P₁ P₂).support, algebraMap c.F S ((BlockLatticeAdmissibility.blockPoly P₁ P₂).coeff m) *
        ∏ b, D (Fin.append F₁ F₂ b) (colOf m b) =
      (∑ m ∈ P₁.support, algebraMap c.F S (P₁.coeff m) * ∏ b, D (F₁ b) (colOf m b)) *
        ∑ m ∈ P₂.support, algebraMap c.F S (P₂.coeff m) * ∏ b, D (F₂ b) (colOf m b) := by
  classical
  have hL : BlockLatticeAdmissibility.letL Dw n₁ n₂ = col (Fin.castAdd n₂) := rfl
  have hR : BlockLatticeAdmissibility.letR Dw n₁ n₂ = col (Fin.natAdd n₁) := rfl
  have key := pairing_mul (k := c.F) (S := S) (BlockLatticeAdmissibility.letL Dw n₁ n₂) (BlockLatticeAdmissibility.letR Dw n₁ n₂)
    (fun m => ∏ b, D (F₁ b) (colOf m b)) (fun m => ∏ b, D (F₂ b) (colOf m b))
    (fun m => ∏ b, D (Fin.append F₁ F₂ b) (colOf m b)) ?_ P₁ P₂
  · exact key
  · intro m₁ m₂
    rw [hL, hR, Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl (fun b _ => ?_)
      rw [Fin.append_left]
      congr 1
      ext ℓ
      unfold colOf
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      exact block_apply_left m₁ m₂ ℓ.1 ℓ.2 b
    · refine Finset.prod_congr rfl (fun b _ => ?_)
      rw [Fin.append_right]
      congr 1
      ext ℓ
      unfold colOf
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      exact block_apply_right m₁ m₂ ℓ.1 ℓ.2 b
