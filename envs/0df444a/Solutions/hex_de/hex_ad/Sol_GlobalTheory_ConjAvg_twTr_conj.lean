-- Prove2me | solution 1 for GlobalTheory.ConjAvg.twTr_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:57:40.292348+00:00
-- url     : https://prove2.me/submissions/74241be6-ac7d-4fe4-992b-299910281f6a

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpMemFixed
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_38.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfNotFinite
import Theorems.hex_1c.hex_34.Thm_GlobalTheory_ConjAvg_conj_mem
import Theorems.hex_e9.hex_37.Thm_GlobalTheory_ConjAvg_isHecke_conj
import Theorems.hex_18.hex_73.Thm_GlobalTheory_ConjAvg_levOp_id_mem
import Theorems.hex_b9.hex_12.Thm_GlobalTheory_ConjAvg_rho_mem_fixed
import Theorems.hex_c7.hex_a4.Thm_GlobalTheory_ConjAvg_trace_of_not_finite
import Theorems.hex_43.hex_47.Thm_GlobalTheory_TwTrLevel_finite_supp
import Theorems.hex_fc.hex_3d.Thm_GlobalTheory_TwTrLevel_levOp_apply
import Theorems.hex_32.hex_53.Thm_GlobalTheory_TwTrLevel_mem_fixed_iff
import Theorems.hex_11.hex_95.Thm_GlobalTheory_TwTrLevel_out_eq_of_inv
import Theorems.hex_9c.hex_bf.Thm_GlobalTheory_TwTrLin_twTr_eq
import Theorems.hex_cd.hex_74.Thm_P2M_GlobalTheory_ConjAvg_conj_mem__9301724a07c9
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ConjAvg
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (ρ : Representation ℂ G V) {K K' : Subgroup G} (hK'o : IsOpen (K' : Set G)) (hle : K' ≤ K)
    (hn : (K'.subgroupOf K).Normal) {j : G} (hj : j ∈ K) {f : G → ℂ} (hf : IsHecke K' f) :
    twTr ρ K K' (fun g => f (j⁻¹ * g * j)) LinearMap.id = twTr ρ K K' f LinearMap.id := by
  have hfj := isHecke_conj hle hn hj hf
  have c1 := levOp_id_mem ρ K K' hK'o hf
  have c2 := levOp_id_mem ρ K K' hK'o hfj
  rw [GlobalTheory.TwTrLin.twTr_eq _ _ _ _ _ c2, GlobalTheory.TwTrLin.twTr_eq _ _ _ _ _ c1]
  have hs := GlobalTheory.TwTrLevel.finite_supp K' hK'o f hf.1
  have hsj := GlobalTheory.TwTrLevel.finite_supp K' hK'o _ hfj.1
  let P : fixed ρ K' →ₗ[ℂ] fixed ρ K' := (ρ j).restrict (rho_mem_fixed ρ hle hn hj)
  let Q : fixed ρ K' →ₗ[ℂ] fixed ρ K' := (ρ j⁻¹).restrict (rho_mem_fixed ρ hle hn (K.inv_mem hj))
  let M : fixed ρ K' →ₗ[ℂ] fixed ρ K' := (levOp ρ K K' f LinearMap.id).restrict c1
  have hQP : Q ∘ₗ P = LinearMap.id := by
    ext v
    simp only [P, Q, LinearMap.coe_comp, Function.comp_apply, LinearMap.restrict_coe_apply, LinearMap.id_coe, id_eq]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

  let σ : G ⧸ K' ≃ G ⧸ K' := Quotient.congr
    { toFun := fun x => j⁻¹ * x * j, invFun := fun x => j * x * j⁻¹,
      left_inv := fun x => by group, right_inv := fun x => by group }
    (fun a b => by
      simp only [Equiv.coe_fn_mk]
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
      have e : (j⁻¹ * a * j)⁻¹ * (j⁻¹ * b * j) = j⁻¹ * (a⁻¹ * b) * j := by group
      rw [e]
      refine ⟨fun h => conj_mem' hle hn hj h, fun h => ?_⟩
      have e2 : a⁻¹ * b = j * (j⁻¹ * (a⁻¹ * b) * j) * j⁻¹ := by group
      rw [e2]
      exact conj_mem hle hn hj h)
  have hσ : ∀ x : G, σ (QuotientGroup.mk x) = QuotientGroup.mk (j⁻¹ * x * j) := fun x => rfl
  have key : (levOp ρ K K' (fun g => f (j⁻¹ * g * j)) LinearMap.id).restrict c2 = P ∘ₗ (M ∘ₗ Q) := by
    ext v
    simp only [P, Q, M, LinearMap.coe_comp, Function.comp_apply, LinearMap.restrict_coe_apply]
    have hv := (GlobalTheory.TwTrLevel.mem_fixed_iff ρ K' v).1 v.2
    rw [GlobalTheory.TwTrLevel.levOp_apply ρ K K' _ _ _ hsj, GlobalTheory.TwTrLevel.levOp_apply ρ K K' _ _ _ hs, map_smul]
    congr 1
    simp only [LinearMap.id_apply]
    have hfin : (Function.support fun q : G ⧸ K' => f q.out • ρ q.out (ρ j⁻¹ (v : V))).Finite :=
      hs.subset (Function.support_smul_subset_left (fun q : G ⧸ K' => f q.out) _)
    have hm := AddMonoidHom.map_finsum (ρ j).toAddMonoidHom hfin
    simp only [LinearMap.toAddMonoidHom_coe] at hm
    rw [hm]
    set T : G → V := fun x => f x • ρ (j * x * j⁻¹) (v : V) with hT
    have hTinv : ∀ x, ∀ k ∈ K', T (x * k) = T x := by
      intro x k hk
      have e : j * (x * k) * j⁻¹ = (j * x * j⁻¹) * (j * k * j⁻¹) := by group
      show f (x * k) • ρ (j * (x * k) * j⁻¹) (v : V) = f x • ρ (j * x * j⁻¹) (v : V)
      rw [(hf.2 k hk x).2, e, map_mul, Module.End.mul_apply, hv _ (conj_mem hle hn hj hk)]
    have h1 : ∀ q : G ⧸ K', ρ j (f q.out • ρ q.out (ρ j⁻¹ (v : V))) = T q.out := by
      intro q
      simp only [hT, map_smul, ← Module.End.mul_apply, ← map_mul, mul_assoc]
    have h2 : ∀ q : G ⧸ K', f (j⁻¹ * q.out * j) • ρ q.out (v : V) = T (σ q).out := by
      intro q
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rw [hσ, GlobalTheory.TwTrLevel.out_eq_of_inv K' T hTinv]
      have e : j * (j⁻¹ * q.out * j) * j⁻¹ = q.out := by group
      simp only [hT, e]
    simp_rw [h1, h2]
    exact finsum_comp_equiv σ (f := fun q : G ⧸ K' => T q.out)
  rw [key]
  by_cases hfin : Module.Finite ℂ (fixed ρ K')
  · rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, hQP, LinearMap.comp_id]
  · rw [trace_of_not_finite hfin, trace_of_not_finite hfin]
