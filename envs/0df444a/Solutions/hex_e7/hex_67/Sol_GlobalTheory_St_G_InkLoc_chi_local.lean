-- Prove2me | solution 1 for GlobalTheory.St.G.InkLoc.chi_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:52:58.49613+00:00
-- url     : https://prove2.me/submissions/2a251766-e364-4aae-a220-de2582ff4cf1

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_9a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlace
import Definitions.hex_d1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeCarryIffForallPlace
import Definitions.hex_8f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameConditionCharacterLocal
import Theorems.hex_a5.hex_5e.Thm_GlobalTheory_St_G_InkLoc_prV_algebraMap
import Theorems.hex_c1.hex_ea.Thm_GlobalTheory_St_G_InkLoc_unit_mem
import Theorems.hex_85.hex_96.Thm_GlobalTheory_St_G_InkLoc_finite_places
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_St_G_InkLoc_hR_mem
import Theorems.hex_de.hex_1e.Thm_GlobalTheory_St_G_InkLoc_prV_supSum
import Theorems.hex_8e.hex_3c.Thm_GlobalTheory_St_G_InkLoc_mem_prod_iff
import Theorems.hex_d3.hex_7f.Thm_GlobalTheory_St_G_InkLoc_not_both
import Theorems.hex_2e.hex_f9.Thm_P2M_GlobalTheory_St_G_InkLoc_cast_ne_zero__a5af7187e634
import Theorems.hex_bc.hex_cf.Thm_GlobalTheory_St_G_InkLoc_psi_sum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_07.hex_3e.Thm_Formalism_UG_P_afsplit_decomp
import Theorems.hex_5d.hex_40.Thm_Formalism_UG_P_afsplit_one_apply
import Theorems.hex_d2.hex_2d.Thm_Formalism_UG_P_afsplit_prV_eps
import Theorems.hex_a1.hex_72.Thm_Formalism_UG_P_afsplit_prV_eps_ne
import Theorems.hex_d3.hex_4e.Thm_Formalism_UG_P_afsplit_prV_tmul
import Theorems.hex_34.hex_da.Thm_GlobalTheory_St_G_IntAd_mem_of_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open Formalism.UG.P
namespace GlobalTheory.St.G.InkLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
private theorem prV_mem_of_mem_OAd (v : HeightOneSpectrum (𝓞 F)) {a : E ⊗[F] Ad F} (ha : a ∈ OAd F E) :
    prV (E := E) v a ∈ intV E v := by
  have ha' : a ∈ Subring.closure (Set.range (fun x : intOE E => (x : E) ⊗ₜ[F] (1 : Ad F)) ∪
      Set.range (fun z : intAd F => (1 : E) ⊗ₜ[F] (z : Ad F))) := ha
  have hle : Subring.closure (Set.range (fun x : intOE E => (x : E) ⊗ₜ[F] (1 : Ad F)) ∪
      Set.range (fun z : intAd F => (1 : E) ⊗ₜ[F] (z : Ad F))) ≤ (intV E v).comap (prV (E := E) v) := by
    rw [Subring.closure_le]
    rintro _ (⟨⟨x, hx⟩, rfl⟩ | ⟨⟨z, hz⟩, rfl⟩)
    · show prV (E := E) v ((x : E) ⊗ₜ[F] (1 : Ad F)) ∈ intV E v
      rw [afsplit_prV_tmul]
      exact Subring.subset_closure (Or.inl ⟨⟨x, hx⟩, by rw [afsplit_one_apply]⟩)
    · show prV (E := E) v ((1 : E) ⊗ₜ[F] z) ∈ intV E v
      rw [afsplit_prV_tmul]
      exact Subring.subset_closure (Or.inr ⟨⟨z v, hz v⟩, rfl⟩)
  exact hle ha'
section Frame
variable {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {k : ℕ} {gp : Fin 2 → ℕ}
  {L : Submodule (𝓞 E) (Fin n → E)}
end Frame
end GlobalTheory.St.G.InkLoc
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open Formalism.UG.P
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.InkLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {k : ℕ} {gp : Fin 2 → ℕ}
  {L : Submodule (𝓞 E) (Fin n → E)}
namespace GlobalTheory.St.G.InkLoc
theorem _root_.solution (Fr : AdFrame σ J (hat F L) (gp 0 * gp 1) k) (hp : ∀ i, (gp i).Prime) (hne : gp 0 ≠ gp 1)
    (hint : ∀ x ∈ L, x ∈ dualSet (σ : E →+* E) J L) (y : GL (Fin n) (E ⊗[F] Ad F))
    (hy : y ∈ stabGL (hat F L)) :
    Fr.chi y = ∏ i : Fin 2, ∏ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : (gp i : 𝓞 F) ∈ v.asIdeal),
      Fr.locChi v (bc (prV (E := E) v) y) := by
  classical
  have hg0 : gp 0 * gp 1 ≠ 0 := Nat.mul_ne_zero (hp 0).ne_zero (hp 1).ne_zero
  have hfin := finite_places (F := F) _ (cast_ne_zero' _ hg0)
  obtain ⟨S, hS⟩ : ∃ S : Finset (HeightOneSpectrum (𝓞 F)), S = hfin.toFinset := ⟨_, rfl⟩
  have hmemS : ∀ v, v ∈ S ↔ ((gp 0 * gp 1 : ℕ) : 𝓞 F) ∈ v.asIdeal := by
    intro v
    rw [hS, hfin.mem_toFinset]
    rfl
  have hy' : ∀ x, x ∈ hat F L ↔ y.1 *ᵥ x ∈ hat F L := hy
  obtain ⟨a, ha⟩ : ∃ a : E ⊗[F] Ad F, a = algebraMap F (E ⊗[F] Ad F) (((gp 0 * gp 1 : ℕ) : F)⁻¹) *
      supSum (hR σ J (Ad F)) Fr.b Fr.bd y.1 := ⟨_, rfl⟩
  have hloc : ∀ v, Fr.locChi v (bc (prV (E := E) v) y) = Fr.psi (afsplitEps E v * a) := by
    intro v
    rw [AdFrame.locChi, ← prV_supSum σ J v Fr.b Fr.bd y,
      ← prV_algebraMap (E := E) v (((gp 0 * gp 1 : ℕ) : F)⁻¹), ← map_mul, ← ha, afsplit_decomp]
  have hsup : supSum (hR σ J (Ad F)) Fr.b Fr.bd y.1 ∈ OAd F E := by
    unfold supSum
    refine Subring.sum_mem _ fun i _ => ?_
    split_ifs with hi
    · exact hR_mem σ J L hint (Fr.bd_mem i) ((hy' _).mp (Fr.b_mem _))
    · exact Subring.zero_mem _
  have hrest : (1 - ∑ v ∈ S, afsplitEps E v) * a ∈ OAd F E := by
    apply IntAd.mem_of_local
    intro w
    rw [map_mul, map_sub, map_one, map_sum]
    by_cases hw : w ∈ S
    · rw [Finset.sum_eq_single w (fun v _ hvw => afsplit_prV_eps_ne v w (Ne.symm hvw))
        (fun h => absurd hw h), afsplit_prV_eps, sub_self, zero_mul]
      exact Subring.zero_mem _
    · rw [Finset.sum_eq_zero (fun v hv => afsplit_prV_eps_ne v w (fun h => hw (h ▸ hv))), sub_zero, one_mul,
        ha, map_mul, prV_algebraMap]
      exact Subring.mul_mem _ (unit_mem w _ (fun h => hw ((hmemS w).mpr h))) (prV_mem_of_mem_OAd w hsup)
  have hsplit : a = ∑ v ∈ S, afsplitEps E v * a + (1 - ∑ v ∈ S, afsplitEps E v) * a := by
    rw [← Finset.sum_mul]
    ring
  have hchi : Fr.chi y = ∏ v ∈ S, Fr.locChi v (bc (prV (E := E) v) y) := by
    rw [AdFrame.chi, ← ha, hsplit, Fr.psi_add, psi_sum Fr S (fun v => afsplitEps E v * a),
      Fr.psi_int _ hrest, mul_one]
    exact Finset.prod_congr rfl fun v _ => (hloc v).symm
  have hcond : ∀ i : Fin 2, (∏ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : (gp i : 𝓞 F) ∈ v.asIdeal),
      Fr.locChi v (bc (prV (E := E) v) y)) =
      ∏ v ∈ S.filter (fun v => (gp i : 𝓞 F) ∈ v.asIdeal), Fr.locChi v (bc (prV (E := E) v) y) := by
    intro i
    apply finprod_cond_eq_prod_of_cond_iff
    intro v _
    rw [Finset.mem_filter, hmemS]
    exact ⟨fun h => ⟨(mem_prod_iff v).mpr ⟨i, h⟩, h⟩, fun h => h.2⟩
  rw [hchi, Fin.prod_univ_two, hcond 0, hcond 1,
    ← Finset.prod_filter_mul_prod_filter_not S (fun v => (gp 0 : 𝓞 F) ∈ v.asIdeal)]
  congr 1
  refine Finset.prod_congr (Finset.filter_congr fun v hv => ?_) fun _ _ => rfl
  have hv' := (mem_prod_iff v).mp ((hmemS v).mp hv)
  rw [Fin.exists_fin_two] at hv'
  constructor
  · intro h0n
    rcases hv' with h0' | h1'
    · exact absurd h0' h0n
    · exact h1'
  · intro h1 h0
    exact not_both hp hne v h0 h1
end GlobalTheory.St.G.InkLoc
