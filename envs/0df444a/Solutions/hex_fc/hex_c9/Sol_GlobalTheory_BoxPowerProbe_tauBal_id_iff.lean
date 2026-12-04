-- Prove2me | solution 1 for GlobalTheory.BoxPowerProbe.tauBal_id_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:28:49.613085+00:00
-- url     : https://prove2.me/submissions/b6906dc4-205e-4f4e-8325-ff8484698851

import Mathlib
import Definitions.hex_f6.hex_82.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowPf
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerRosatiTauBalAction
import Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesMetRankOne
import Definitions.hex_5c.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_InhTate
import Definitions.hex_e6.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ConclusionNotEmpty
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_EndCalc_Rep_one
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_49.hex_49.Thm_GlobalTheory_PowBalanceProbe_tauBal_id
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_30.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_pt2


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Out.InhTate
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BoxPowerProbe
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.BoxPowerProbe
theorem _root_.solution (D : DegPre R) (hr : RosatiAdj D.P.A D.P.L (𝟙 _) (𝟙 _)) (a a' : D.X → D.X) :
    D.TauBal (𝟙 _) (𝟙 _) a a' ↔ ∀ y y' z J, Good D.P.L z J →
      val (D.tau (a y) y') (𝟙 _) z J = val (D.tau y (a' y')) (𝟙 _) z J := by
  have one : ∀ (u : LB.Gen (LB.LinComb D.P.L (rosatiφ D.P.A (𝟙 _) (𝟙 _)) rosatiε)), u.IsGen →
      LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (zero2 D.P.A)) (LB.oneGen D.P.L) →
      ∀ y y' z J, Good D.P.L z J → val (LB.pullGen D.P.L _ _ u (D.pt2 y y')) (𝟙 _) z J = 1 := by
    intro u hu hn y y' z J hJ
    have := val_corr hJ (GlobalTheory.PowBalanceProbe.tauBal_id D u hu hn y y') (𝟙 _)
    rw [val_mul hJ] at this
    exact mul_eq_left.1 this
  constructor
  · intro h y y' z J hJ
    obtain ⟨u, hu, hn⟩ := exists_ros GlobalTheory.globalFns_holds D.P.isAb D.P.isLB _ _ hr
    have := val_corr hJ (h u hu hn y y') (𝟙 _)
    rwa [val_mul hJ, one u hu hn y y' z J hJ, _root_.mul_one] at this
  · intro h u hu hn y y'
    refine corr_of_val D.P.isLB fun z J hJ => ?_
    rw [val_mul hJ, one u hu hn y y' z J hJ, _root_.mul_one]
    exact h y y' z J hJ
end GlobalTheory.BoxPowerProbe
