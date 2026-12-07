-- Prove2me | solution 2 for GlobalTheory.shortSeries_blockProduct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:58:59.073991+00:00
-- url     : https://prove2.me/submissions/f4d71c82-2a58-49ff-a3f2-c447321dbf99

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
import Theorems.hex_fb.hex_46.Thm_GlobalTheory_ShortBlock_blockPoly_mem_harmL
import Theorems.hex_87.hex_19.Thm_GlobalTheory_ShortBlock_shortValAt_mul
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_e1.hex_79.Thm_GlobalTheory_ShortLawsCompare_blockLat_eq
import Theorems.hex_de.hex_ed.Thm_GlobalTheory_ShortLawsCompare_latAdm_iff
import Theorems.hex_54.hex_ec.Thm_GlobalTheory_ShortLawsCompare_latOK_block
import Theorems.hex_31.hex_d2.Thm_GlobalTheory_ShortLawsCompare_levOK_block
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_6a.hex_60.Thm_GlobalTheory_shortThetaValue_existsUnique_natural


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
open GlobalTheory
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory
theorem _root_.solution : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)] (nab : NabV Xo c), IsNab Xo c nab → ∀ bad : ℕ, GlobalTheory.IndefiniteRowSideFullHecke.BlockLatticeAdmissibility.BlockProduct Xo c nab bad := by
  intro hC E _ _ _ H Dw l Xo c _ nab hn bad n₁ n₂ Λ₁ Λ₂ h₁ h₂ N k₁ k₂
  have hA : IndefiniteRowSideFullHecke.BlockLatticeAdmissibility.LatAdm l bad (IndefiniteRowSideFullHecke.BlockLatticeAdmissibility.blockLat Λ₁ Λ₂) := by
    rw [ShortLawsCompare.latAdm_iff, ShortLawsCompare.blockLat_eq]
    exact ShortLawsCompare.latOK_block ((ShortLawsCompare.latAdm_iff bad Λ₁).1 h₁)
      ((ShortLawsCompare.latAdm_iff bad Λ₂).1 h₂)
  have hK : (IndefiniteRowSideFullHecke.BlockLatticeAdmissibility.blockLat Λ₁ Λ₂).LevOK N l.M := by
    rw [ShortLawsCompare.blockLat_eq]
    exact ShortLawsCompare.levOK_block k₁ k₂
  refine ⟨⟨hA, hK⟩, fun a₁ a₂ P₁ P₂ p₁ p₂ => ⟨ShortBlock.blockPoly_mem_harmL p₁ p₂, ?_⟩⟩
  intro w₁ w₂ S _ _ y v₁ v₂ v s₁ s₂
  have hm := ShortBlock.shortValAt_mul hC nab hn p₁ p₂ w₁ w₂ y s₁ s₂
  constructor
  · intro hv
    have hP := ShortBlock.blockPoly_mem_harmL p₁ p₂
    exact ((shortThetaValue_existsUnique_natural abelianSchemeLaws_all.1 hC E H Dw l Xo c nab hn (n₁ + n₂)
      (IndefiniteRowSideFullHecke.BlockLatticeAdmissibility.blockLat Λ₁ Λ₂) N hA.1 hA.2.2 hK (a₁ + a₂) _ hP.1 (IndefiniteRowSideFullHecke.BlockLatticeAdmissibility.blockDat w₁ w₂) 1).1 S y).unique hv hm
  · rintro rfl
    exact hm
end GlobalTheory
