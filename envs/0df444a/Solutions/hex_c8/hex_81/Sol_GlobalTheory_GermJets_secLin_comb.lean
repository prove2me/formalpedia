-- Prove2me | solution 1 for GlobalTheory.GermJets.secLin_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:23:13.62495+00:00
-- url     : https://prove2.me/submissions/438a1db0-240c-461b-b4a6-d9082e2a2a14

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_23.hex_09.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralDegenerationFamilyBaseChangeExtensionFie
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCharactersSpanJets
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ValSerGermFnVal
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_ad.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGenOfTop
import Theorems.hex_17.hex_16.Thm_GlobalTheory_GermJets_fam_sum_f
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GermJets
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {D : DegData V (maximalIdeal V)}
  {F : Type} [Field F] [Algebra (FractionRing V) F] {k : ℕ}
namespace GlobalTheory.GermJets
theorem _root_.solution {l : ℕ} (c : Fin l → F) {θ : Fin l → Fam D.toPre F k} {f : Fin l → ∀ α, D.toPre.SecB k α}
    (h : ∀ i α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k) ((θ i).s α) (D.toPre.famφB α)
      (DegPre.famε k) (f i α) (DegPre.prB D.toPre F).left 1) (α : D.toPre.X) :
    GeneratorPullback.SecLin D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k) ((∑ i, c i • θ i).s α) (D.toPre.famφB α)
      (DegPre.famε k) (fun i => f i α) (DegPre.prB D.toPre F).left
      (fun i => scal (fst (TF (R := V) F) D.toPre.P.A).left (c i)) := by
  intro j₁ j₂ hc
  erw [fam_sum_f, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := h i α j₁ j₂ hc
  simp only [resTop, map_one, _root_.one_mul] at e
  erw [smul_f, map_mul, SecOps.resTop_res]
  exact congrArg₂ (· * ·) rfl e.symm
end GlobalTheory.GermJets
