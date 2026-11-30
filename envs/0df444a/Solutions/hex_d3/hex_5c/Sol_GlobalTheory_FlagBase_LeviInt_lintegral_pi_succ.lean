-- Prove2me | solution 1 for GlobalTheory.FlagBase.LeviInt.lintegral_pi_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:47:00.85065+00:00
-- url     : https://prove2.me/submissions/1e1d0662-762e-4296-ba92-390fb87b635f

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_cb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralRpowNegChangeOfVariable
import Definitions.hex_6f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSqStatement
import Definitions.hex_19.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLeviRealPlacesProductMeasureStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_75.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorIntegralModIntegralPointsLe
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.LeviInt
namespace GlobalTheory.FlagBase.LeviInt
theorem _root_.solution {a : ℕ} {X : Fin (a + 1) → Type} [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (ν i)] (f : (∀ i, X i) → ENNReal) (hf : Measurable f) :
    ∫⁻ z, f z ∂Measure.pi ν =
      ∫⁻ x, ∫⁻ y, f (Fin.insertNth 0 x y) ∂(Measure.pi fun i => ν (Fin.succAbove 0 i)) ∂ν 0 := by
  rw [← (MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove ν 0)).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) f]
  refine (lintegral_prod (fun q => f ((MeasurableEquiv.piFinSuccAbove X 0).symm q)) ?_).trans ?_
  · exact (hf.comp (MeasurableEquiv.measurable _)).aemeasurable
  · rfl
end GlobalTheory.FlagBase.LeviInt
