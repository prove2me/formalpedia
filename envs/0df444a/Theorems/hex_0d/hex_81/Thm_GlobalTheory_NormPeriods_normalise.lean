-- Prove2me | Theorems.hex_0d.hex_81.Thm_GlobalTheory_NormPeriods_normalise
-- name    : GlobalTheory.NormPeriods.normalise
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:28:16.16882+00:00
-- url     : https://prove2.me/theorems/0d81f737-eaad-5c2f-94ee-4f879dace2e7
-- title:
--   Norm Periods: normalise
-- statement:
--   The Norm Periods construction uses the normalise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPeriodMapExists.lean#L37-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPeriodMapExists.lean#L37-L82

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_0e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCInfOfIsDualRiemann
import Definitions.hex_3e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymTranslate
import Definitions.hex_92.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAbelianLogarithm
import Definitions.hex_6f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelsIsHolomorphicLatticeFamily
import Definitions.hex_6b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAnalyticLocalLatticeBasis
import Definitions.hex_c4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnLeftInverse
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_0e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPeriodMapExists
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov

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
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat transl IsFactor IsMetric)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Real CategoryTheory.Obj
open GlobalTheory GlobalTheory.TorsionForm
open Filter Topology GlobalTheory.HermFrame GlobalTheory.ShFam.Hor.LogCh
open scoped ComplexOrder
open GlobalTheory GlobalTheory.NormPeriods
variable {g : ℕ}

theorem GlobalTheory.NormPeriods.normalise {G : Matrix (Fin g) (Fin g) ℂ} (hG : G.PosDef) {p : Fin g ⊕ Fin g → Fin g → ℂ}
    (h : ∀ i j, (form G (p i) (p j)).im = -Matrix.J (Fin g) ℝ i j) :
    IsUnit (colR p).det ∧ IsSiegel ((colR p)⁻¹ * colL p) ∧
      (∀ z w, form G (colR p *ᵥ z) (colR p *ᵥ w) = GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.herm ((colR p)⁻¹ * colL p) z w) ∧
      ∀ x, colR p *ᵥ per ((colR p)⁻¹ * colL p) x = ∑ i, x i • p i := by sorry
