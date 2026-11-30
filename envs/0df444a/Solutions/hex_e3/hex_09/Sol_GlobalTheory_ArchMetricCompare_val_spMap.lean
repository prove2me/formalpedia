-- Prove2me | solution 1 for GlobalTheory.ArchMetricCompare.val_spMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:45:26.687553+00:00
-- url     : https://prove2.me/submissions/d12137fe-36bd-4bc0-a24a-e1f133a1b3f3

import Mathlib
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_L2SquaredNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchMetricCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt.Arch GlobalTheory.IndefiniteRowSideFullHecke.L2SquaredNorms
open Filter Topology
attribute [local instance] Over.cartesianMonoidalCategory
variable {X Y : Scheme.{0}}
variable {K : Type} [Field K]
namespace GlobalTheory.ArchMetricCompare
theorem _root_.solution (σ : K →+* ℂ) (V : (Sp K).Opens) (h : ⊤ ≤ V) (f : Γ(Sp K, V)) :
    valAt' (spMap σ) V f = σ (valR (A := K) (𝟙 (Sp K)) V f) := by
  have h' : ⊤ ≤ (spMap σ ≫ 𝟙 (Sp K)) ⁻¹ᵁ V := by rw [Category.comp_id]; exact (le_spMap_iff σ V).2 h
  have e := TangentOrigin.evalPt_spMap_comp σ (𝟙 (Sp K)) V h h' f
  rw [← TangentOrigin.valAt'_eq_evalPt, Category.comp_id] at e
  rw [e, valR, dif_pos (show ⊤ ≤ 𝟙 (Sp K) ⁻¹ᵁ V from h)]
  rfl
end GlobalTheory.ArchMetricCompare
