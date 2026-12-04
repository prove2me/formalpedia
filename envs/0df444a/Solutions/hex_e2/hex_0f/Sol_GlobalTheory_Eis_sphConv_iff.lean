-- Prove2me | solution 1 for GlobalTheory.Eis.sphConv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:06:49.886862+00:00
-- url     : https://prove2.me/submissions/fdc5b0a1-274d-42f1-bb97-aa60709470bc

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Theorems.hex_79.hex_68.Thm_GlobalTheory_Eis_leftInv_of_mem
import Theorems.hex_96.hex_6f.Thm_GlobalTheory_Eis_isIwasawa_Khat
import Theorems.hex_5e.hex_b8.Thm_GlobalTheory_Eis_SphConv_isEisFamily_flat
import Theorems.hex_92.hex_2a.Thm_GlobalTheory_Eis_sph_mem
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_02.hex_87.Thm_GlobalTheory_Doubling_IsIwasawa_iwAbs_of_mem
import Theorems.hex_d9.hex_6b.Thm_GlobalTheory_Doubling_hgtH_pos
import Theorems.hex_f2.hex_70.Thm_GlobalTheory_Doubling_npow_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_LFun_npow_add
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis
open scoped NNReal ENNReal ComplexConjugate
open Filter Topology Set MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D)
variable {V} {a : GL (Fin V.rank) (AE D)} {μ : (AE D)ˣ →* Circle}
variable {Φ Ψ E : ℂ → GA D (dblSp V) → ℂ} {φ ψ : GA D (dblSp V) → ℂ} {U : Set ℂ} {s s₀ : ℂ} {n : ℤ} {k : ℕ}
variable (hI : HasIwasawa D.sp.cm.sig (dblSp V).gram (Khat V a)) {s₁ : ℂ} (hφ : φ ∈ degPS V a μ s₁)
include hI hφ
open scoped Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
omit hφ
namespace GlobalTheory.Eis
theorem _root_.solution : SphConv V a ↔ IsEisFamily V (sph V a) ∧
    ∀ σ : ℝ, (V.rank : ℝ) / 2 < σ → 1 ≤ (eis V (sph V a σ) 1).re := by
  have h1 : IsHeckeChar D 1 := ⟨continuous_const, fun _ => rfl⟩
  have h2 : ∀ (σ : ℝ) g, sph V a σ g = ((hgt V a g : ℝ) ^ (σ + (V.rank : ℝ) / 2) : ℝ) := fun σ g => by
    rw [Complex.ofReal_cpow (NNReal.coe_nonneg _)]; push_cast; rfl
  refine ⟨fun hs => ⟨?_, fun σ hσ => ?_⟩, fun h σ hσ => ((h.1 σ hσ).2 1).congr fun q => ?_⟩
  · rw [show sph V a = flat V a (sph V a 0) 0 from funext fun s => funext fun g => by
      exact (congrArg (npow _) (by ring)).trans (npow_add (hgtH_pos g) _ _)]
    exact hs.isEisFamily_flat hI (sph_mem hI 0) h1
  · have h3 : eis V (sph V a σ) 1 = (∑' q : SiegelCosets V,
        (hgt V a (q.out : GQ (dblSp V)) : ℝ) ^ (σ + (V.rank : ℝ) / 2) : ℝ) := by
      rw [Complex.ofReal_tsum]; exact tsum_congr fun q => by rw [term, mul_one, h2]
    have h4 := term_mk (leftInv_of_mem h1 (sph_mem hI σ)) 1 1
    rw [term, mul_one, h2, h2, Complex.ofReal_inj, OneMemClass.coe_one, mul_one,
      show hgt V a 1 = 1 from (isIwasawa_Khat hI).iwAbs_of_mem (one_mem _), NNReal.coe_one, Real.one_rpow] at h4
    rw [h3, Complex.ofReal_re, ← h4]
    exact (hs σ hσ).le_tsum _ fun _ _ => by positivity
  · rw [term, mul_one, h2, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
end GlobalTheory.Eis
