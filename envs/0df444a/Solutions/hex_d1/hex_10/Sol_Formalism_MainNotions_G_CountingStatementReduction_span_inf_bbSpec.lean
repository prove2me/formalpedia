-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.span_inf_bbSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:36:27.418618+00:00
-- url     : https://prove2.me/submissions/34c0ddd5-75cc-41a6-9c74-fb31a89d67c6

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_17.hex_fb.Thm_Formalism_MainNotions_G_CountingStatementReduction_intPol_le_bbSpec
import Theorems.hex_44.hex_dd.Thm_Formalism_MainNotions_G_CountingStatementReduction_exists_smul_mem_intPol
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (hV : ValuationProperties p O) {σ : Type} (sp : ℕ) (W : Submodule (KK O) (MvPolynomial σ (KK O))) :
    Submodule.span (KK O) ((W.restrictScalars O ⊓ bbSpec O p σ sp : Submodule O (MvPolynomial σ (KK O))) :
      Set (MvPolynomial σ (KK O))) = W := by
  apply le_antisymm
  · exact Submodule.span_le.2 fun x hx => hx.1
  · intro x hx
    obtain ⟨d, hd, hdx⟩ := exists_smul_mem_intPol (O := O) x
    have hdK : algebraMap O (KK O) d ≠ 0 :=
      (map_ne_zero_iff (algebraMap O (KK O)) (IsFractionRing.injective O (KK O))).2 hd
    have h1 : d • x ∈ (W.restrictScalars O ⊓ bbSpec O p σ sp : Submodule O (MvPolynomial σ (KK O))) := by
      refine ⟨?_, intPol_le_bbSpec hV σ sp hdx⟩
      show d • x ∈ W
      rw [← algebraMap_smul (KK O) d x]
      exact W.smul_mem _ hx
    have h2 : x = (algebraMap O (KK O) d)⁻¹ • (d • x) := by
      rw [← algebraMap_smul (KK O) d x, smul_smul, inv_mul_cancel₀ hdK, one_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
end Formalism.MainNotions.G.CountingStatementReduction
