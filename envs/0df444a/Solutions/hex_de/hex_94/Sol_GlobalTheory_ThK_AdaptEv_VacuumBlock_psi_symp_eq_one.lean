-- Prove2me | solution 1 for GlobalTheory.ThK.AdaptEv.VacuumBlock.psi_symp_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:23:30.244903+00:00
-- url     : https://prove2.me/submissions/418338c6-d203-4b38-9a2f-4fa80708fd01

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_b9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictionAndProduct
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_a4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntAddConjEqOneOfBaseGood
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_9a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosHomApply
import Definitions.hex_f6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAdaptedDecomp
import Definitions.hex_8f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensAddRight
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensAdapted
import Definitions.hex_00.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DotProductSplitBlocks
import Definitions.hex_fe.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrLocalOfActs
import Definitions.hex_e4.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatPosIndicatorMemSB
import Definitions.hex_68.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanesDarbouxReordering
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_6d.hex_52.Thm_GlobalTheory_VacCocycle_psi_half_symp_add
import Theorems.hex_01.hex_aa.Thm_GlobalTheory_exists_int_add_conj_eq_one_of_base_good
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv GlobalTheory.ThK.AdaptEv.VacuumBlock
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.AdaptEv.VacuumBlock
theorem _root_.solution {σ : E →ₐ[F] E} (B : Base F E) (hB : B.IsGood σ) {n d : ℕ} (X : Spc F E n) (W : Spc F E d)
    (r s r' s' : ℕ) (hX : X.IsHerm σ B r s) (hW : W.IsSkew σ B r' s')
    (co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F X.J) (incM F W.J)) (Fin n × Fin d)) (v : Pl F) :
    ∀ γ ∈ latAtV X W v, ∀ γ' ∈ latAtV X W v,
      B.ψ (symp (R := AF F) (cA σ) (-1) (incM F X.J) (incM F W.J) γ γ') = 1 := by
  intro γ hγ γ' hγ'
  obtain ⟨θ, hθ⟩ := GlobalTheory.exists_int_add_conj_eq_one_of_base_good B hB
  have h1 := GlobalTheory.VacCocycle.psi_half_symp_add B hB X W r s r' s' hX hW θ hθ v γ hγ γ' hγ'
  have h2 := GlobalTheory.VacCocycle.psi_half_symp_add B hB X W r s r' s' hX hW θ hθ v γ' hγ' γ hγ
  rw [add_comm γ' γ] at h2
  set S := symp (R := AF F) (cA σ) (-1) (incM F X.J) (incM F W.J) γ γ' with hS
  have hanti : symp (R := AF F) (cA σ) (-1) (incM F X.J) (incM F W.J) γ' γ = -S := by
    rw [hS, co.form, co.form]; ring
  rw [hanti] at h2
  have hne : ∀ x : AF F, B.ψ x ≠ 0 := fun x h => by
    have := AddChar.map_add_eq_mul B.ψ x (-x)
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at this
    exact one_ne_zero this
  set a := B.ψ (⅟(2 : AF F) * symp (R := AF F) (cA σ) (inclR (F := F) (AF F) (θ : E)) (incM F X.J) (incM F W.J) γ γ)
  set b := B.ψ (⅟(2 : AF F) * symp (R := AF F) (cA σ) (inclR (F := F) (AF F) (θ : E)) (incM F X.J) (incM F W.J) γ' γ')
  have hab : a * b ≠ 0 := mul_ne_zero (hne _) (hne _)
  have h3 : B.ψ (-(⅟(2 : AF F) * S)) = B.ψ (⅟(2 : AF F) * S) := by
    have := h1.symm.trans h2
    rw [mul_comm b a, mul_neg, neg_neg] at this
    exact mul_left_cancel₀ hab this
  have h4 : S = ⅟(2 : AF F) * S + -(-(⅟(2 : AF F) * S)) := by
    rw [neg_neg, ← two_mul, ← mul_assoc, mul_invOf_self, one_mul]
  rw [h4, AddChar.map_add_eq_mul, ← h3, ← AddChar.map_add_eq_mul, neg_neg, neg_add_cancel, AddChar.map_zero_eq_one]
end GlobalTheory.ThK.AdaptEv.VacuumBlock
