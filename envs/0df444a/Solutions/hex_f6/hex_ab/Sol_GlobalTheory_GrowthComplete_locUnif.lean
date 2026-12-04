-- Prove2me | solution 1 for GlobalTheory.GrowthComplete.locUnif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:29:51.226382+00:00
-- url     : https://prove2.me/submissions/a1bf2369-0238-4bf5-9060-f3e637c79742

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_63.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RWordRTrAdelic
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspFunctionClosedUnderOperations
import Definitions.hex_1c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSobolevCauchyTendstoSmoothLimit
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_43.hex_de.Thm_GlobalTheory_Size_height_laws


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
theorem _root_.solution {ι : Type} {l : Filter ι} {u : ι → GA D V → ℂ}
    (h : Tendsto (fun i => growthSize V N (u i - f)) l (𝓝 0)) : TendstoLocallyUniformly u f l := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  have hc : Continuous (height V) := (height_laws V).2.2.2.2
  refine ⟨height V ⁻¹' Set.Iio (height V x + 1), (hc.isOpen_preimage _ isOpen_Iio).mem_nhds ?_, ?_⟩
  · show height V x < height V x + 1
    linarith
  have h1x : 1 ≤ height V x := (height_laws V).1 x
  have hH : 0 < (height V x + 1) ^ N := pow_pos (by linarith) N
  have hδ : 0 < ε / (2 * (height V x + 1) ^ N) := by positivity
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h) _ (ENNReal.ofReal_pos.2 hδ)] with i hi y hy
  have hb := (growthSize_le_iff hδ.le).1 hi y
  have h1 : 1 ≤ height V y := (height_laws V).1 y
  have hy' : height V y ^ N ≤ (height V x + 1) ^ N :=
    pow_le_pow_left₀ (by linarith) (le_of_lt (show height V y < height V x + 1 from hy)) N
  rw [dist_comm, dist_eq_norm]
  calc ‖u i y - f y‖ ≤ ε / (2 * (height V x + 1) ^ N) * height V y ^ N := hb
    _ ≤ ε / (2 * (height V x + 1) ^ N) * (height V x + 1) ^ N := mul_le_mul_of_nonneg_left hy' hδ.le
    _ = ε / 2 := by field_simp
    _ < ε := by linarith
end GlobalTheory.GrowthComplete
