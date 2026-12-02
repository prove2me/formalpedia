-- Prove2me | solution 1 for GlobalTheory.ModelLatExamples.eq_latP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:12:25.445228+00:00
-- url     : https://prove2.me/submissions/298a54b0-60f9-42b1-bc2e-76a83db01aed

import Mathlib
import Definitions.hex_d3.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupAtUnit
import Definitions.hex_78.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_NegLogEpStar
import Definitions.hex_e4.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelDataX
import Definitions.hex_e6.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLattice
import Definitions.hex_f8.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GamAtOfLawsCore
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_LatticeAndConstantUnique
import Definitions.hex_1a.hex_43.Def_Development_AbelianVarietyTheory_Counterexamples_ThetaValuation_UniformMultiplier
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
import Theorems.hex_73.hex_95.Thm_Formalism_L2_Pj_AA_ne_zero
import Theorems.hex_77.hex_fd.Thm_GlobalTheory_ModelLatticeCheck_AA_ne_zero
import Theorems.hex_85.hex_b2.Thm_GlobalTheory_ModelLatticeCheck_le_of_span_le
import Theorems.hex_67.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_lat_eq_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatB
  ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLat
open GlobalTheory GlobalTheory.ModelLatExamples
namespace GlobalTheory.ModelLatExamples
theorem _root_.solution {r : ℕ} (D : D7) (Λ L : Submodule (𝓞 D.host.E) (Fin r → D.host.E))
    (h : Λ = Submodule.span (𝓞 D.host.E) {v | ∃ a ∈ D.host.AA, ∃ u ∈ L, v = a • u}) : L = lattice₂ D Λ := by
  have h2 := lat_eq_span Formalism.IndefR.Fin.factPrincipalDatum Λ
  apply le_antisymm
  · exact GlobalTheory.ModelLatticeCheck.le_of_span_le _ (GlobalTheory.ModelLatticeCheck.AA_ne_zero D) _ _ (by rw [← h, ← h2])
  · exact GlobalTheory.ModelLatticeCheck.le_of_span_le _ (GlobalTheory.ModelLatticeCheck.AA_ne_zero D) _ _ (by rw [← h, ← h2])
end GlobalTheory.ModelLatExamples
