-- Prove2me | solution 1 for GlobalTheory.T.chernTop_density_model_metric_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:05:08.950469+00:00
-- url     : https://prove2.me/submissions/52b3eacd-817b-4b9c-9392-259eebac3650

import Mathlib
import Definitions.hex_ee.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernTopDensityModelMetricOrigin
import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_ec.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCompEquiv
import Definitions.hex_ad.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernTopDensityModelMetricOriginStatement
import Theorems.hex_7b.hex_63.Thm_GlobalTheory_DomainDens_chernTop_model_origin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (p q n : ℕ) (h : Fintype.card (ι × Fin p × Fin q) = n), GlobalTheory.GoodMetric.chernTop (m := fun _ : ι => p) (∏ τ : ι, (MvPolynomial.C ((-1 : ℝ) ^ p) * MvPolynomial.X (τ, p)) ^ q) (fun u τ => Matrix.transpose (hP (unflat (GlobalTheory.UnifDens.flatL h u) τ))⁻¹) 0 = GlobalTheory.TrueCx.grassConst p q ^ Fintype.card ι := by
  first | exact @GlobalTheory.DomainDens.chernTop_model_origin | exact GlobalTheory.DomainDens.chernTop_model_origin | (intros; apply GlobalTheory.DomainDens.chernTop_model_origin <;> assumption)
end _root_.GlobalTheory.T
