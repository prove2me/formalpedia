-- Prove2me | solution 1 for GlobalTheory.ArcQ.Isolate.exists_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:45:30.529825+00:00
-- url     : https://prove2.me/submissions/a71a948c-a200-430e-85c9-ad7171470c87

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e4.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_BetaPf
import Definitions.hex_bc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntEqOfWeightedSumEqWithSmallErrors
import Theorems.hex_aa.hex_42.Thm_GlobalTheory_ArcQ_Isolate_eq_zero_of_trace
import Theorems.hex_44.hex_6e.Thm_GlobalTheory_ArcQ_Isolate_exists_sym
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_b7.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_FreeQuotientRank_exists_int_avoid
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.Isolate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.ArcQ.Isolate
theorem _root_.solution (S : Finset E) (hS : ∀ μ ∈ S, μ ≠ 0 ∧ cc μ = μ) :
    ∃ t : 𝓞 E, cc (t : E) = t ∧ ∀ μ ∈ S, Algebra.trace ℚ E (μ * t) ≠ 0 := by
  classical
  let e := (Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ (𝓞 E))).symm
  let b := (RingOfIntegers.basis E).reindex e.symm
  let w : E → Fin (Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E))) → ℝ :=
    fun μ j => ((Algebra.trace ℚ E (μ * (b j : E)) : ℚ) : ℝ)
  have hw : ∀ (μ : E) (n : Fin _ → ℤ), ((Algebra.trace ℚ E (μ * ((∑ j, n j • b j : 𝓞 E) : E)) : ℚ) : ℝ) =
      ∑ j, w μ j * n j := by
    intro μ n
    have : ((∑ j, n j • b j : 𝓞 E) : E) = ∑ j, n j • (b j : E) := by simp
    rw [this, Finset.mul_sum, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, map_zsmul]
    simp [w, mul_comm]
  obtain ⟨n, hn⟩ := ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.exists_int_avoid (S.image w) (by
    intro z hz h0
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hz
    apply (hS μ hμ).1
    apply eq_zero_of_trace
    intro a
    have := hw μ (b.repr a)
    rw [b.sum_repr a, h0] at this
    simpa using this)
  obtain ⟨t, ht, ht'⟩ := exists_sym (∑ j, n j • b j)
  refine ⟨t, ht, fun μ hμ h => hn _ (Finset.mem_image_of_mem w hμ) ?_⟩
  rw [ht' μ (hS μ hμ).2] at h
  rw [← hw]
  have : Algebra.trace ℚ E (μ * ((∑ j, n j • b j : 𝓞 E) : E)) = 0 := by linarith
  rw [this]; simp
end GlobalTheory.ArcQ.Isolate
