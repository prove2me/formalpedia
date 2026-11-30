-- Prove2me | solution 1 for GlobalTheory.KZ.GalCont.galB_sub_mem_of_Pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:27:13.190212+00:00
-- url     : https://prove2.me/submissions/9e5e0447-edc8-466b-86c9-4515ab4c3e88

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KmapSubMemOfASet
import Theorems.hex_dd.hex_b9.Thm_GlobalTheory_KZ_GalCont_cyc_sub_one_mem
import Theorems.hex_4e.hex_47.Thm_GlobalTheory_KZ_GalCont_kmap_sub_mem_A
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GalCont
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.GalCont
theorem _root_.solution [IsAlgClosure ℚ Ω] (X : Tower Ω ε) (l w : ℕ) [Fact l.Prime] (b : X.Fn l)
    (hb : b ∈ X.Pol l w) (n : ℕ) :
    ∃ E : Finset Ω, ∀ s : Ω ≃ₐ[ℚ] Ω, (∀ x ∈ E, s x = x) →
      ∀ u, (X.galB l s b - b) u ∈ (idl l) ^ n • (⊤ : Submodule ℤ_[l] (X.Khat l)) := by
  classical
  obtain ⟨c, hcA, hbc⟩ := hb
  choose Ec hEc using fun i => kmap_sub_mem_A X l (c i) (hcA i) n
  obtain ⟨Ez, hEz⟩ := cyc_sub_one_mem (Ω := Ω) l n
  refine ⟨Ez ∪ Finset.univ.biUnion Ec, fun s hs u => ?_⟩
  have hχ := hEz s (fun x hx => hs x (Finset.mem_union_left _ hx))
  have hk : ∀ i, X.kmap l (X.gal s) (c i) - c i ∈ (idl l) ^ n • (⊤ : Submodule ℤ_[l] (X.Khat l)) :=
    fun i => hEc i s (fun x hx => hs x (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩)))
  set χ := (cyclotomicCharacter Ω l s.toRingEquiv : ℤ_[l]) with hχdef
  have hgal : X.galB l s b u = X.kmap l (X.gal s) (b ![u 0, χ * u 1]) := rfl
  rw [Pi.sub_apply, hgal, hbc, hbc, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => ?_
  simp only [map_smul, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpow : χ ^ (w - (i : ℕ)) - 1 ∈ (idl l) ^ n := by
    obtain ⟨d, hd⟩ := sub_dvd_pow_sub_pow χ 1 (w - (i : ℕ))
    rw [one_pow] at hd
    rw [hd]
    exact Ideal.mul_mem_right _ _ hχ
  have heq : (u 0 ^ (i : ℕ) * (χ * u 1) ^ (w - (i : ℕ))) • X.kmap l (X.gal s) (c i) -
      (u 0 ^ (i : ℕ) * u 1 ^ (w - (i : ℕ))) • c i =
      (u 0 ^ (i : ℕ) * (χ * u 1) ^ (w - (i : ℕ))) • (X.kmap l (X.gal s) (c i) - c i) +
      ((u 0 ^ (i : ℕ) * u 1 ^ (w - (i : ℕ))) * (χ ^ (w - (i : ℕ)) - 1)) • c i := by
    rw [mul_pow]
    module
  rw [heq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hk i))
    (Submodule.smul_mem_smul (Ideal.mul_mem_left _ _ hpow) Submodule.mem_top)
end GlobalTheory.KZ.GalCont
