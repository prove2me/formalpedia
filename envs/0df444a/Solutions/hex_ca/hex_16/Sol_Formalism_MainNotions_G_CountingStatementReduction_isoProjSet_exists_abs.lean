-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.isoProjSet_exists_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:13:08.872691+00:00
-- url     : https://prove2.me/submissions/7ef910b0-f110-48a1-83fb-2d2c6c16feca

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction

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
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (E : GLOps n K V) (hT : (⨆ mu : Fin n → ℤ, isoSub E mu) = ⊤)
    (hI : iSupIndep (isoSub E)) (T : Set (Fin n → ℤ)) : ∃ e, IsIsoProjSet E T e := by
  have hd : Disjoint (⨆ i ∈ T, isoSub E i) (⨆ i ∈ Tᶜ, isoSub E i) := hI.disjoint_biSup_biSup disjoint_compl_right
  have hc : Codisjoint (⨆ i ∈ T, isoSub E i) (⨆ i ∈ Tᶜ, isoSub E i) := by
    rw [codisjoint_iff, eq_top_iff, ← hT]
    refine iSup_le fun mu => ?_
    by_cases h : mu ∈ T
    · exact le_sup_of_le_left (le_iSup₂_of_le mu h le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le mu h le_rfl)
  have hC : IsCompl (⨆ i ∈ T, isoSub E i) (⨆ i ∈ Tᶜ, isoSub E i) := ⟨hd, hc⟩
  refine ⟨Submodule.projection _ _ hC, ?_, ?_⟩
  · intro lam hlam x hx
    have hxA : x ∈ (⨆ i ∈ T, isoSub E i) := (le_iSup₂_of_le lam hlam le_rfl : isoSub E lam ≤ _) hx
    exact Submodule.projection_apply_of_mem_left hC hxA
  · intro mu hmu x hx
    have hxB : x ∈ (⨆ i ∈ Tᶜ, isoSub E i) := (le_iSup₂_of_le mu hmu le_rfl : isoSub E mu ≤ _) hx
    exact Submodule.projection_apply_of_mem_right hC hxB
end Formalism.MainNotions.G.CountingStatementReduction
