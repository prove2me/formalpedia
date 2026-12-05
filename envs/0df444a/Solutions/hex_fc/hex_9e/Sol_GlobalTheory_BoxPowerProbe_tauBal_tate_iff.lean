-- Prove2me | solution 1 for GlobalTheory.BoxPowerProbe.tauBal_tate_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:10:32.462845+00:00
-- url     : https://prove2.me/submissions/930ca37a-d78d-4172-860e-8b082d4d2180

import Mathlib
import Definitions.hex_f6.hex_82.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowPf
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerRosatiTauBalAction
import Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesMetRankOne
import Definitions.hex_5c.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_InhTate
import Definitions.hex_e6.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ConclusionNotEmpty
import Theorems.hex_0f.hex_73.Thm_GlobalTheory_BoxPowerProbe_gm_pi_zpow_injective
import Theorems.hex_2a.hex_8f.Thm_GlobalTheory_BoxPowerProbe_good_tate
import Theorems.hex_87.hex_a2.Thm_GlobalTheory_BoxPowerProbe_nonempty_TK
import Theorems.hex_a2.hex_30.Thm_GlobalTheory_BoxPowerProbe_rosati_tate
import Theorems.hex_fc.hex_c9.Thm_GlobalTheory_BoxPowerProbe_tauBal_id_iff
import Theorems.hex_7a.hex_0d.Thm_GlobalTheory_BoxPowerProbe_val_tau_tate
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
theorem solution (a a' : ℤ → ℤ) :
    tatePre.TauBal (𝟙 _) (𝟙 _) a a' ↔ ∀ y y', a y * y' = y * a' y' := by
  refine (tauBal_id_iff tatePre rosati_tate a a').trans ⟨fun h y y' => ?_, fun h y y' z J _ => ?_⟩
  · obtain ⟨z⟩ := nonempty_TK
    have := h y y' z (fun _ => PUnit.unit) (good_tate _ _)
    erw [val_tau_tate, val_tau_tate] at this
    have := gm_pi_zpow_injective z this
    linarith
  · erw [val_tau_tate, val_tau_tate]
    have k : ∀ y y' : ℤ, 2 * a y * y' = 2 * y * a' y' := fun y y' => by linarith [h y y']
    exact congrArg (fun t : ℤ => gm (𝟙 _) z ⊤ (pi0 ^ t)) (k y y')
