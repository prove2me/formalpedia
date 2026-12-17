-- Prove2me | solution 1 for GlobalTheory.T.potential_chern_form_smooth_function_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:45:24.244491+00:00
-- url     : https://prove2.me/submissions/1978f972-bb44-4489-a4c4-7de4e1ab3c43

import Mathlib
import Definitions.hex_29.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChernFormSmoothFunctionExists
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_03.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChernFormSmoothFunctionExistsStatement
import Theorems.hex_62.hex_0a.Thm_GlobalTheory_BdClass_bd_form_eq
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → ∀ (D : D7) (O : Setup D) (x : GlobalTheory.ShFam.ToroidalCompactificationData O.s) (P : PolOf x O.Φ), O.CoreWith x P → ∀ (A : SlopeTestRemainingChoices O.Y) (T : Real0 O.Y) (H : Ht O.Y) (R : O.Reads A T H) (c : O.s.Comp) (σ : Fin ((T.M c).n + 1)) (m : (GlobalTheory.TrueGeo.cxSt D.what₂.LL).Met (O.var c) ((R.man c).ε σ) (P.bd c)) (L : ReciprocityTheory.AnForm.M.LocPot ((T.M c).X σ)), IsPot ((R.man c).pt σ) m L → ReciprocityTheory.AnForm.M.IsPotential ((T.M c).A σ) L → ∃ g : (T.M c).X σ → ℝ, ((T.M c).A σ).Smooth g ∧ LeviEq ((T.M c).A σ) L ((T.F c).th A.dir σ + ((T.F c).a σ).rsmul (-1) + ReciprocityTheory.AnForm.M.LocPot.ofFun g) := by
  first | exact @GlobalTheory.BdClass.bd_form_eq | exact GlobalTheory.BdClass.bd_form_eq | (intros; apply GlobalTheory.BdClass.bd_form_eq <;> assumption)
end _root_.GlobalTheory.T
