-- Prove2me | solution 1 for GlobalTheory.DetIdeal.detSpan_bdual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:53:02.774154+00:00
-- url     : https://prove2.me/submissions/be074617-74c8-4241-b5bf-3b95b52d4b2d

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_e4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetIdealSelfDualLatticeAndInterStandard
import Theorems.hex_65.hex_d2.Thm_GlobalTheory_DetIdeal_detSpan_bdual_mul_le
import Theorems.hex_64.hex_60.Thm_GlobalTheory_BetaEx_det_mem
import Theorems.hex_5c.hex_70.Thm_GlobalTheory_BetaEx_mem_detSet
import Theorems.hex_d5.hex_28.Thm_GlobalTheory_BetaEx_row_update_mem
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetIdeal
open NumberField Formalism.L2.Pj GlobalTheory.BetaEx
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
omit [NumberField E]
namespace GlobalTheory.DetIdeal
theorem _root_.solution (S : Submodule (𝓞 E) (Fin n → E)) (J : Ideal (𝓞 E)) (hJ : J • detSpan S = 1) :
    detSpan (bdual S) = Submodule.map (Algebra.linearMap (𝓞 E) E) J := by
  classical
  have h1 : (1 : E) ∈ J • detSpan S := by rw [hJ]; exact Submodule.one_le.1 le_rfl
  have hint : ∀ y ∈ J, ∀ d ∈ detSpan S, y • d ∈ (1 : Submodule (𝓞 E) E) := fun y hy d hd =>
    hJ ▸ Submodule.smul_mem_smul hy hd
  apply le_antisymm
  · intro x hx
    have : ∀ z ∈ J • detSpan S, x * z ∈ Submodule.map (Algebra.linearMap (𝓞 E) E) J := by
      intro z hz
      refine Submodule.smul_induction_on hz ?_ ?_
      · intro y hy d hd
        obtain ⟨b, hb⟩ := Submodule.mem_one.1 (detSpan_bdual_mul_le S (Submodule.mul_mem_mul hx hd))
        refine ⟨y * b, J.mul_mem_right b hy, ?_⟩
        rw [Algebra.linearMap_apply, map_mul, hb, mul_smul_comm, Algebra.smul_def]
      · intro a b ha hb
        rw [mul_add]; exact add_mem ha hb
    simpa using this 1 h1
  · let K : Ideal (𝓞 E) := (detSpan S * detSpan (bdual S)).comap (Algebra.linearMap (𝓞 E) E)
    have h2 : J • detSpan S ≤ Submodule.map (Algebra.linearMap (𝓞 E) E) K.radical := by
      refine Submodule.smul_le.2 fun y hy d hd => ?_
      have : detSpan S ≤ (Submodule.map (Algebra.linearMap (𝓞 E) E) K.radical).comap
          (LinearMap.lsmul (𝓞 E) E y) := by
        refine Submodule.span_le.2 fun d hd => ?_
        obtain ⟨v, hv, rfl⟩ := (mem_detSet _ d).1 hd
        obtain ⟨b, hb⟩ := Submodule.mem_one.1 (hint y hy _ (det_mem v hv))
        refine ⟨b, ⟨n, ?_⟩, hb⟩
        have hw : ∀ i, ((y : E) • v.adjugate.transpose) i ∈ bdual S := by
          intro i m hm
          have e : ((y : E) • v.adjugate.transpose) i ⬝ᵥ m = y • (v.updateRow i m).det := by
            rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose]
            change ((y : E) • v.adjugate.transpose i) ⬝ᵥ m = _
            rw [smul_dotProduct]
            rfl
          rw [e]
          exact hint y hy _ (det_mem _ (row_update_mem v hv i m hm))
        have h3 := Submodule.mul_mem_mul (det_mem v hv) (det_mem _ hw)
        change algebraMap (𝓞 E) E (b ^ n) ∈ detSpan S * detSpan (bdual S)
        convert h3 using 1
        rw [map_pow, hb, Matrix.det_smul, Matrix.det_transpose, mul_left_comm, ← Matrix.det_mul,
          Matrix.mul_adjugate, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← mul_pow]
        rfl
      exact this hd
    obtain ⟨b, hb, hb1⟩ := h2 h1
    obtain rfl : b = 1 := RingOfIntegers.ext (by simpa using hb1)
    obtain ⟨k, hk⟩ := hb
    have h4 : (1 : E) ∈ detSpan S * detSpan (bdual S) := by simpa [K] using hk
    rintro _ ⟨y, hy, rfl⟩
    have : ∀ z ∈ detSpan S * detSpan (bdual S), y • z ∈ detSpan (bdual S) := by
      intro z hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro d hd c hc
        obtain ⟨b, hb⟩ := Submodule.mem_one.1 (hint y hy d hd)
        rw [← smul_mul_assoc, ← hb, ← Algebra.smul_def]
        exact Submodule.smul_mem _ b hc
      · intro a b ha hb
        rw [smul_add]; exact add_mem ha hb
    simpa [Algebra.smul_def] using this 1 h4
end GlobalTheory.DetIdeal
