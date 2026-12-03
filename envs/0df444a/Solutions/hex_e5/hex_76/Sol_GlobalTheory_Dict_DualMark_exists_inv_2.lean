-- Prove2me | solution 2 for GlobalTheory.Dict.DualMark.exists_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:00:34.970225+00:00
-- url     : https://prove2.me/submissions/956c0712-731c-415a-926d-46324c45fa1a

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Theorems.hex_c3.hex_ee.Thm_GlobalTheory_Dict_DualMark_smul_eq_nsmul
import Theorems.hex_46.hex_47.Thm_GlobalTheory_Dict_DualMark_nsmul_mem
import Theorems.hex_f4.hex_87.Thm_GlobalTheory_Dict_DualMark_map_mem
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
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
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.DualMark
variable {R P A : Type} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
variable {s : R →+* R} {I J : Ideal R} {m : ℕ} {c : R} {B : LinearMap.BilinForm ℤ P} {C : LinearMap.BilinForm ℤ A}
namespace GlobalTheory.Dict.DualMark
theorem _root_.solution [Module.Projective R P] (hIJ : J * I ≤ Ideal.span {(m : R)}) (hmJ : (m : R) ∈ J)
    (hc : c ∈ I) (hc1 : c - 1 ∈ J) (mk : A →ₗ[R] P)
    (inj : ∀ a ∈ I • (⊤ : Submodule R A), (∃ u, mk a = m • u) → ∃ b, a = m • b)
    (surj : ∀ v ∈ I • (⊤ : Submodule R P), ∃ a ∈ I • (⊤ : Submodule R A), ∃ u, v = mk a + m • u) :
    ∃ f : P →ₗ[R] A, ∀ a ∈ I • (⊤ : Submodule R A), ∃ b, f (mk a) = a + m • b := by
  have hIJ' : I * J ≤ Ideal.span {(m : R)} := mul_comm I J ▸ hIJ
  let q := Submodule.mapQ (J • (⊤ : Submodule R A)) (J • (⊤ : Submodule R P)) mk fun a ha => map_mem mk ha
  have hi : ∀ a, mk a ∈ J • (⊤ : Submodule R P) → a ∈ J • (⊤ : Submodule R A) := fun a ha => by
    obtain ⟨b, hb⟩ := inj (c • a) (Submodule.smul_mem_smul hc trivial) (by
      rw [map_smul]; exact smul_eq_nsmul hIJ' hc ha)
    have : a = m • b - (c - 1) • a := by rw [sub_smul, one_smul, hb]; simp
    rw [this]
    exact sub_mem (nsmul_mem hmJ b) (Submodule.smul_mem_smul hc1 trivial)
  have hq : Function.Surjective (q ∘ₗ (J • (⊤ : Submodule R A)).mkQ) := by
    intro v
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨a, -, u, hu⟩ := surj (c • v) (Submodule.smul_mem_smul hc trivial)
    refine ⟨a, (Submodule.Quotient.eq _).2 ?_⟩
    have : mk a - v = (c - 1) • v - m • u := by rw [sub_smul, one_smul, hu]; abel
    rw [this]
    exact sub_mem (Submodule.smul_mem_smul hc1 trivial) (nsmul_mem hmJ u)
  obtain ⟨f, hf⟩ := Module.projective_lifting_property _ (J • (⊤ : Submodule R P)).mkQ hq
  refine ⟨f, fun a ha => ?_⟩
  have h1 : f (mk a) - a ∈ J • (⊤ : Submodule R A) := hi _ (by
    rw [map_sub]; exact (Submodule.Quotient.eq _).1 (LinearMap.congr_fun hf (mk a)))
  obtain ⟨b, hb⟩ := smul_eq_nsmul hIJ' hc h1
  obtain ⟨b', hb'⟩ := smul_eq_nsmul hIJ hc1 (sub_mem (map_mem f (map_mem mk ha)) ha)
  refine ⟨b - b', ?_⟩
  rw [smul_sub, ← hb, ← hb', sub_smul, one_smul]
  abel
end GlobalTheory.Dict.DualMark
