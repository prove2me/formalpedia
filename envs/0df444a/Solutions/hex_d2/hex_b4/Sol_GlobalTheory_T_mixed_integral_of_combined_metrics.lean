-- Prove2me | solution 1 for GlobalTheory.T.mixed_integral_of_combined_metrics
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:56:41.367457+00:00
-- url     : https://prove2.me/submissions/472b6803-4f53-4f6c-9458-eeae1475448f

import Mathlib
import Definitions.hex_ef.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralOfCombinedMetrics
import Mathlib
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgAtlasAtlasOf
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MSmoothOfWeightIffIsCInf
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_9c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralOfCombinedMetricsStatement
import Theorems.hex_74.hex_17.Thm_GlobalTheory_CombChern_mInt_combPot_eq_inter
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O GlobalTheory.TrueGeo GlobalTheory.ProjVar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.ChernDegree → ∀ (F : Type) [Field F] [NumberField F] (Y : GlobalTheory.ProjVar.Var F) (e : ℕ) (M : Man e) (I : ManIs M Y) (a : Fin (M.n + 1)) (ι : Type) [Fintype ι] (Δ : ι → Y.Dv) (m : ∀ i (σ : F →+* ℂ), (cxSt F).Met Y σ (Δ i)) (b : ι → ℤ) (Q : ι → LocPot (M.X a)), Y.dim = e → (∀ i σ, (cxSt F).mSmooth Y σ (Δ i) (m i σ)) → (∀ i, IsPot (I.pt a) (m i (I.ε a)) (Q i) ∧ IsPotential (M.A a) (Q i)) → mInt (M.A a) (fun _ => InhabCalc.combPot Q (fun i => (b i : ℝ)) (fun _ => 0)) (fun _ => 1) = (Y.inter (fun _ => ∑ i, b i • Δ i) : ℝ) := by
  first | exact @GlobalTheory.CombChern.mInt_combPot_eq_inter | exact GlobalTheory.CombChern.mInt_combPot_eq_inter | (intros; apply GlobalTheory.CombChern.mInt_combPot_eq_inter <;> assumption)
end _root_.GlobalTheory.T
