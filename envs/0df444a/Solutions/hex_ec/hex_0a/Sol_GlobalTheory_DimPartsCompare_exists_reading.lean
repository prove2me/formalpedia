-- Prove2me | solution 1 for GlobalTheory.DimPartsCompare.exists_reading
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:43:19.977481+00:00
-- url     : https://prove2.me/submissions/175e03a0-70c4-4452-9574-b5118cfceea3

import Mathlib
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LinearCoefficientData
import Definitions.hex_f8.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BadPlacesGoodCoefficients
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_df.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeToPartFrob
import Definitions.hex_6b.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelsSemisimpleParameterGLFiniteFieldStatement
import Definitions.hex_46.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquarefreeMonicPolyLabelsSemisimpleParameterStatement
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameLabelsOfGenerator
import Definitions.hex_91.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicCharacterEqProdSuperdiagonalSum
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicShapeIntegralWeightGoodEmbedding
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Definitions.hex_5a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LemmaLSeriesWeightsOfGreenCuspidalParametrisatio
import Definitions.hex_e5.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TameGeneratorWindow
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Theorems.hex_a6.hex_1a.Thm_GlobalTheory_DimPartsCompare_isTypeDatum_of_norm
import Theorems.hex_9c.hex_a7.Thm_Formalism_L2_DIV_mem_primesOf
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_60.hex_2d.Thm_GlobalTheory_PartsOccurProof_below_of_match
import Theorems.hex_75.hex_f8.Thm_GlobalTheory_SumWCompare_exists_placeMatch
import Theorems.hex_cb.hex_ac.Thm_GlobalTheory_TypeDatumRefactor_isTypeDatum_of_norm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult
open Formalism.L2.DIV (Pl kP primesOf IsTypeDatum G0 IsGenericPsi mem_primesOf LevelP P0)
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.SumWCompare
open scoped TensorProduct
open GlobalTheory GlobalTheory.DimPartsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
variable {D : D7}
namespace GlobalTheory.DimPartsCompare
theorem _root_.solution {L : SizeData₂ D} (hP : ParameterChoice' D L) : ∃ Pg, BadPlacesGoodCoefficients.IsReadingPlaces D Pg ∧
    ∃ b : Pg ≃ LevelCuspCharacters.Sq D.host, BadPlacesGoodCoefficients.IsBelow b ∧ Nonempty (∀ PP : Pg, ZMod (D.host.g (b PP).1) ≃+* kP PP.1) := by
  choose π hK hN using hP.g_norm
  have hπ : IsTypeDatum D.host.g π := isTypeDatum_of_norm fun k => by rw [star_conj]; exact hN k
  obtain ⟨pl, hpl, ⟨red⟩⟩ := exists_placeMatch hπ
  refine ⟨_, ⟨π, hK, hπ, rfl⟩, pl.symm, fun PP => ?_, Classical.nonempty_pi.2 fun PP => ?_⟩
  · rw [← GlobalTheory.PartsOccurProof.below_of_match hpl, Equiv.apply_symm_apply]
  · have := red (pl.symm PP)
    rw [Equiv.apply_symm_apply] at this
    exact ⟨this.symm⟩
end GlobalTheory.DimPartsCompare
