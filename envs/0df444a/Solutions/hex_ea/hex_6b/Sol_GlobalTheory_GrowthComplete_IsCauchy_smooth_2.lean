-- Prove2me | solution 2 for GlobalTheory.GrowthComplete.IsCauchy.smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:45:24.210723+00:00
-- url     : https://prove2.me/submissions/7d5c2b75-3297-4989-a238-9e58e87e3aca

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_63.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RWordRTrAdelic
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspFunctionClosedUnderOperations
import Definitions.hex_1c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSobolevCauchyTendstoSmoothLimit
import Theorems.hex_42.hex_dc.Thm_GlobalTheory_GrowthComplete_exists_lim
import Theorems.hex_56.hex_49.Thm_GlobalTheory_GrowthComplete_IsCauchy_exists_lim
import Theorems.hex_98.hex_cb.Thm_GlobalTheory_GrowthComplete_IsCauchy_rder
import Theorems.hex_e5.hex_54.Thm_GlobalTheory_GrowthComplete_IsCauchy_hasDerivAt
import Theorems.hex_05.hex_c4.Thm_GlobalTheory_GrowthComplete_IsCauchy_continuous
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_57.hex_38.Thm_GlobalTheory_Mem_DerClosed_mem_smFun_of_closed
import Theorems.hex_91.hex_88.Thm_GlobalTheory_Mem_Lift_IsMod_rder
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_6a.hex_32.Thm_GlobalTheory_Size_RapidDecSm_rder
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Grow GlobalTheory.Mem.AutSpace GlobalTheory.Size Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.GrowthComplete
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {V : HSp D} {N : ℕ} {ψ : ℕ → GA D V → ℂ} {f : GA D V → ℂ}
namespace GlobalTheory.GrowthComplete
namespace IsCauchy
theorem _root_.solution (hθ : IsInfFam θ) (h : IsCauchy θ N ψ) (hf : ∀ g, Tendsto (fun n => ψ n g) atTop (𝓝 (f g))) :
    f ∈ SmFun θ V := by
  have hcont : ∀ φ ∈ {φ : GA D V → ℂ | ∃ χ : ℕ → GA D V → ℂ, IsCauchy θ N χ ∧
      ∀ g, Tendsto (fun n => χ n g) atTop (𝓝 (φ g))}, Continuous φ := by
    rintro φ ⟨χ, hχ, hl⟩
    exact hχ.continuous hl
  have hder : ∀ φ ∈ {φ : GA D V → ℂ | ∃ χ : ℕ → GA D V → ℂ, IsCauchy θ N χ ∧
      ∀ g, Tendsto (fun n => χ n g) atTop (𝓝 (φ g))}, ∀ τ', ∀ X' ∈ lieAt V τ',
      ∃ φ' ∈ {φ : GA D V → ℂ | ∃ χ : ℕ → GA D V → ℂ, IsCauchy θ N χ ∧
        ∀ g, Tendsto (fun n => χ n g) atTop (𝓝 (φ g))},
        ∀ g, HasDerivAt (fun t : ℝ => φ (g * oneP θ V τ' X' t)) (φ' g) 0 := by
    rintro φ ⟨χ, hχ, hl⟩ τ' X' hX'
    obtain ⟨φ', hφ'⟩ := (hχ.rder hθ hX').exists_lim
    exact ⟨φ', ⟨_, hχ.rder hθ hX', hφ'⟩, hχ.hasDerivAt hθ hX' hl hφ'⟩
  exact GlobalTheory.Mem.DerClosed.mem_smFun_of_closed D θ hθ V _ hcont hder f ⟨ψ, h, hf⟩
end IsCauchy
end GlobalTheory.GrowthComplete
