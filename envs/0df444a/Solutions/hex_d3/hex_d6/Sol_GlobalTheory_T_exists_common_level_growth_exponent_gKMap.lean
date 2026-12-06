-- Prove2me | solution 1 for GlobalTheory.T.exists_common_level_growth_exponent_gKMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:32:54.440762+00:00
-- url     : https://prove2.me/submissions/7793f488-3761-40e0-b623-acf77ffd2313

import Mathlib
import Definitions.hex_a5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCommonLevelGrowthExponentGKMap
import Mathlib
import Definitions.hex_d1.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KTypeExtension
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_89.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKFinOfMemLowT
import Definitions.hex_cc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSmoothCuspFormFrechetModerateGrowthRepStatement
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_be.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCommonLevelGrowthExponentGKMapStatement
import Theorems.hex_83.hex_f2.Thm_GlobalTheory_GKUnif_exists_level_exponent
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.HarishChandraModules → ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (J : Set (GA D V)) (χ : GA D V → ℂ) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) (T₀ : GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension.KMap M), GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension.IsGKMap θ M J χ μ 𝓕 T₀ → ∃ (U : Subgroup (GA D V)) (N : ℕ), IsOpen (U : Set (GA D V)) ∧ ∀ u, (∀ k ∈ U, k ∈ GfC V → ∀ g, T₀ u (g * k) = T₀ u g) ∧ ∀ d, GlobalTheory.Size.growthSob θ V d N (T₀ u) ≠ ⊤ := by
  first | exact @GlobalTheory.GKUnif.exists_level_exponent | exact GlobalTheory.GKUnif.exists_level_exponent | (intros; apply GlobalTheory.GKUnif.exists_level_exponent <;> assumption)
end _root_.GlobalTheory.T
