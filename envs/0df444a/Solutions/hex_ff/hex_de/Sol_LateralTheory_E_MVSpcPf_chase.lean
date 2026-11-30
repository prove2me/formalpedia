-- Prove2me | solution 1 for LateralTheory.E.MVSpcPf.chase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:58:46.417256+00:00
-- url     : https://prove2.me/submissions/7eebc391-c9d6-4f96-8481-87e91ca0c6f4

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_92.hex_14.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainShortExactSequenceHolds
import Definitions.hex_b4.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_MVSpcPf
import Theorems.hex_ba.hex_4d.Thm_LateralTheory_E_MVSpcPf_pc_comp
import Theorems.hex_a4.hex_1a.Thm_LateralTheory_E_MVSpcPf_pc_addm
import Theorems.hex_09.hex_6d.Thm_LateralTheory_E_MVSpcPf_pc_negm
import Theorems.hex_19.hex_d8.Thm_LateralTheory_E_MVSpcPf_pc_zerom
import Theorems.hex_03.hex_5d.Thm_LateralTheory_E_MVSpcPf_pc_add
import Theorems.hex_60.hex_47.Thm_LateralTheory_E_MVSpcPf_pc_sub
import Theorems.hex_aa.hex_de.Thm_P2M_LateralTheory_E_MVSpcPf_cpre_mk__753dcdb83fd3
import Theorems.hex_f9.hex_99.Thm_P2M_LateralTheory_E_MVSpcPf_cocy___b48d932bbe72
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_f6.hex_05.Thm_LateralTheory_EtaleFoundations_etale_simplicial_cochain_short_exact_sequence_holds
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MVSpcPf
variable {R : Type} [CommRing R] {I : Cx R}
namespace LateralTheory.E.MVSpcPf
theorem _root_.solution (hI : ∀ n, Injective (I.X n)) {K1 KA KB K3 : Cx R} (φ : K1 ⟶ KA) (ψ : K1 ⟶ KB) (u : KA ⟶ K3)
    (v : KB ⟶ K3) (w) (hS : (ShortComplex.mk (biprod.lift φ (-ψ)) (biprod.desc u v) w).ShortExact) (n : ℤ)
    (hc : ∀ c : CohomologyClass K1 I n, ∃ a b, c = cpre (Cocycle.ofHom φ) I n n (zero_add n) a -
      cpre (Cocycle.ofHom ψ) I n n (zero_add n) b)
    (x : CohomologyClass K3 I (n + 1)) (hu : cpre (Cocycle.ofHom u) I _ _ (zero_add _) x = 0)
    (hv : cpre (Cocycle.ofHom v) I _ _ (zero_add _) x = 0) : x = 0 := by
  have hC := fun m => LateralTheory.EtaleFoundations.etale_simplicial_cochain_short_exact_sequence_holds R I hI _ hS m
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [cpre_mk', CohomologyClass.mk_eq_zero_iff] at hu hv
  obtain ⟨m, hm, aU, haU⟩ := hu
  obtain ⟨m', hm', aV, haV⟩ := hv
  have e1 : n = m := by omega
  subst e1
  have e2 : n = m' := by omega
  subst e2
  simp only [Cocycle.mk_coe] at haU haV
  set b : Cochain (KA ⊞ KB) I n := pc biprod.fst aU + pc biprod.snd aV with hbdef
  have hb : δ n (n + 1) b = pc (biprod.desc u v) z.1 := by
    rw [hbdef, δ_add, pc_δ, pc_δ, haU, haV, ← pc_comp, ← pc_comp, ← pc_addm, ← biprod.desc_eq]
  have hαb : δ n (n + 1) (pc (biprod.lift φ (-ψ)) b) = 0 := by
    rw [pc_δ, hb, ← pc_comp, w, pc_zerom]
  obtain ⟨a, b0, hab⟩ := hc (CohomologyClass.mk (Cocycle.mk (pc (biprod.lift φ (-ψ)) b) (n + 1) rfl hαb))
  obtain ⟨a, rfl⟩ := a.mk_surjective
  obtain ⟨b0, rfl⟩ := b0.mk_surjective
  rw [cpre_mk', cpre_mk', ← CohomologyClass.mk_sub, ← sub_eq_zero, ← CohomologyClass.mk_sub,
    CohomologyClass.mk_eq_zero_iff] at hab
  obtain ⟨k, hk, e, he⟩ := hab
  obtain ⟨e2, he2⟩ := (hC k).1 e
  set b2 : Cochain (KA ⊞ KB) I n := pc biprod.fst a.1 + pc biprod.snd b0.1 with hb2def
  have hαb2 : pc (biprod.lift φ (-ψ)) b2 = pc φ a.1 - pc ψ b0.1 := by
    rw [hb2def, pc_add, ← pc_comp, ← pc_comp, biprod.lift_fst, biprod.lift_snd, pc_negm, sub_eq_add_neg]
  have hδb2 : δ n (n + 1) b2 = 0 := by
    rw [hb2def, δ_add, pc_δ, pc_δ, cocy_δ, cocy_δ, pc, pc, Cochain.comp_zero, Cochain.comp_zero, add_zero]
  have hr : pc (biprod.lift φ (-ψ)) (b - b2 - δ k n e2) = 0 := by
    have he2' : pc (biprod.lift φ (-ψ)) e2 = e := he2
    rw [pc_sub, pc_sub, ← pc_δ, he2', he]
    change _ - _ - (pc (biprod.lift φ (-ψ)) b - (pc φ a.1 - pc ψ b0.1)) = 0
    rw [hαb2]; abel
  obtain ⟨c3, hc3⟩ := (hC n).2.1 _ hr
  have hc3' : pc (biprod.desc u v) c3 = _ := hc3
  have hz : pc (biprod.desc u v) (δ n (n + 1) c3 - z.1) = 0 := by
    rw [pc_sub, ← pc_δ]
    change δ n (n + 1) (pc (biprod.desc u v) c3) - _ = 0
    rw [hc3', δ_sub, δ_sub, δ_δ, hδb2, hb]; simp
  have := (hC (n + 1)).2.2 _ hz
  exact (CohomologyClass.mk_eq_zero_iff _).2 ⟨n, rfl, c3, sub_eq_zero.1 this⟩
end LateralTheory.E.MVSpcPf
