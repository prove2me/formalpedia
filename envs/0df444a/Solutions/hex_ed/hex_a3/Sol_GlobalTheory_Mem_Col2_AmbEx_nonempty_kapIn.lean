-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AmbEx.nonempty_kapIn
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:24:24.149414+00:00
-- url     : https://prove2.me/submissions/0f7f3f2e-4b39-4e69-b078-81f4a37be1f2

import Mathlib
import Definitions.hex_79.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralHalf
import Definitions.hex_a6.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyIsoKGStatement
import Definitions.hex_eb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexLinearExtensionOfTraceIsometryStatement
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMemStatement
import Definitions.hex_b3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMulIntegralAtSplitPrimeStatement
import Definitions.hex_6b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfDualLatticeStandardAtRationalPrimeStatement
import Definitions.hex_0f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeOverSplitNotMemConjStatement
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComapSingleSpanAlgebraMapNumberFieldStatement
import Definitions.hex_db.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteExtensionCapitulationComplexStatement
import Definitions.hex_c5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCurveLatticeStatement
import Definitions.hex_aa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMulMemInvHalfDifferent
import Theorems.hex_bc.hex_3e.Thm_GlobalTheory_Mem_Col2_AmbEx_exists_gen_pow
import Theorems.hex_0d.hex_39.Thm_GlobalTheory_Mem_Col2_AmbEx_exists_int_mul_mem_invHalfDifferent
import Theorems.hex_1b.hex_1e.Thm_GlobalTheory_Mem_Col2_AmbEx_exists_move
import Theorems.hex_6c.hex_7c.Thm_GlobalTheory_Mem_Col2_AmbEx_fourCopiesInvHalfDifferent_fg
import Theorems.hex_f3.hex_d6.Thm_GlobalTheory_Mem_Col2_AmbEx_fourCopiesInvHalfDifferent_selfDual
import Theorems.hex_36.hex_90.Thm_GlobalTheory_Mem_Col2_AmbEx_mem_fourCopiesInvHalfDifferent_iff
import Theorems.hex_2a.hex_82.Thm_GlobalTheory_Mem_Col2_AmbEx_nonempty_isoK
import Theorems.hex_ae.hex_43.Thm_GlobalTheory_Mem_Col2_HostK_conjK_conjK
import Theorems.hex_92.hex_ba.Thm_GlobalTheory_Mem_Col2_HostK_exists_norm_int
import Theorems.hex_c4.hex_b0.Thm_GlobalTheory_T_exists_prime_over_split_not_mem_conj
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Matrix
open scoped BigOperators
namespace AmbEx
variable {R : Ranks} (H : Host R)
theorem exists_atP (p : ℕ) (hp : p.Prime) (hs : Th.SplitK H p) : ∃ γ : Th.IsoK H (Tau R), Th.AtP γ p := by
  classical
  obtain ⟨γ⟩ := nonempty_isoK H
  obtain ⟨𝔭, α, β, hp𝔭, hα, hβ, hαβ⟩ := GlobalTheory.T.exists_prime_over_split_not_mem_conj R H p hp hs
  have hiso : ∀ x y, ∑ w, γ.g x w * HostK.conjK H (γ.g y w) = ∑ a, Algebra.trace H.K H.E (x a * H.conj (y a)) := fun x y => by
    apply (algebraMap H.K H.E).injective
    rw [← γ.isom, map_sum]
    exact Finset.sum_congr rfl fun w _ => map_mul _ _ _
  let L : Submodule (𝓞 H.K) (Fin 4 × Tau R → H.K) := (lat4 H).map (γ.g.toLinearMap.restrictScalars (𝓞 H.K))
  have hm : ∀ x, γ.g x ∈ L ↔ x ∈ lat4 H := fun x =>
    ⟨fun ⟨y, hy, e⟩ => (γ.g.injective e : y = x) ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  obtain ⟨u, hu, s, hsp, h1, h2⟩ := exists_move H.K (HostK.conjK H) (Fin 4 × Tau R) p 𝔭 α β L (HostK.conjK_conjK H)
    (HostK.exists_norm_int H) hp hp𝔭 hα hβ hαβ ((fourCopiesInvHalfDifferent_fg H).map _)
    (by
      rw [eq_top_iff]
      rintro v -
      obtain ⟨x, rfl⟩ := γ.g.surjective v
      choose N hN hx using fun a => exists_int_mul_mem_invHalfDifferent H (x a)
      have h0 : ((∏ a, N a : ℤ) : H.K) ≠ 0 := Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => hN a)
      rw [← Submodule.smul_mem_iff _ h0, ← γ.g.map_smul]
      refine Submodule.subset_span ((hm _).2 ((mem_fourCopiesInvHalfDifferent_iff H _).2 fun a => ?_))
      have := (H.AA0 : Submodule (𝓞 H.E) H.E).smul_of_tower_mem (∏ b ∈ Finset.univ.erase a, N b) (hx a)
      rw [Pi.smul_apply, Algebra.smul_def, map_intCast, ← Finset.prod_erase_mul _ _ (Finset.mem_univ a), Int.cast_mul, mul_assoc,
        ← zsmul_eq_mul]
      exact this)
    (fun v => by
      obtain ⟨x, rfl⟩ := γ.g.surjective v
      rw [hm, fourCopiesInvHalfDifferent_selfDual]
      constructor
      · rintro h _ ⟨y, hy, rfl⟩
        exact (hiso x y).symm ▸ h y hy
      · intro h y hy
        exact hiso x y ▸ h _ ((hm y).2 hy))
  refine ⟨⟨γ.g.trans u, fun x y => ?_⟩, fun x hx => ⟨s, hsp, h1 _ ((hm x).2 ((mem_fourCopiesInvHalfDifferent_iff H x).2 hx))⟩, fun v hv => ⟨s, hsp, fun a => ?_⟩⟩
  · rw [← hiso, ← hu, map_sum]
    exact Finset.sum_congr rfl fun w _ => (map_mul (algebraMap H.K H.E) (u (γ.g x) w) (HostK.conjK H (u (γ.g y) w))).symm
  · have h3 := h2 v hv
    rw [← γ.g.apply_symm_apply (u.symm v), ← γ.g.map_smul, hm, mem_fourCopiesInvHalfDifferent_iff] at h3
    have h4 := h3 a
    rwa [Pi.smul_apply, Algebra.smul_def, map_natCast] at h4
end AmbEx
end GlobalTheory.Mem.Col2
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Matrix
open scoped BigOperators
open GlobalTheory.Mem.Col2.AmbEx
variable {R : Ranks} (H : Host R)
theorem solution (γ₀ : Th.IsoK H (Tau R)) : Nonempty (Th.KapIn γ₀) := by
  classical
  have h2 : Th.SplitK H 2 := Or.inl rfl
  have hpp : ∀ p : ℕ, ∃ 𝔭 : HeightOneSpectrum (𝓞 H.K), p.Prime → Th.SplitK H p → (p : 𝓞 H.K) ∈ 𝔭.asIdeal := fun p => by
    by_cases h : p.Prime ∧ Th.SplitK H p
    · obtain ⟨𝔭, -, -, h1, -⟩ := GlobalTheory.T.exists_prime_over_split_not_mem_conj R H p h.1 h.2
      exact ⟨𝔭, fun _ _ => h1⟩
    · obtain ⟨𝔭, -⟩ := GlobalTheory.T.exists_prime_over_split_not_mem_conj R H 2 Nat.prime_two h2
      exact ⟨𝔭, fun a b => absurd ⟨a, b⟩ h⟩
  have hga : ∀ p : ℕ, ∃ γ : Th.IsoK H (Tau R), p.Prime → Th.SplitK H p → Th.AtP γ p := fun p => by
    by_cases h : p.Prime ∧ Th.SplitK H p
    · obtain ⟨γ, h1⟩ := exists_atP H p h.1 h.2
      exact ⟨γ, fun _ _ => h1⟩
    · exact ⟨γ₀, fun a b => absurd ⟨a, b⟩ h⟩
  choose pp hpp using hpp
  choose ga hga using hga
  choose pi hpi using fun p => exists_gen_pow (pp p)
  choose rt hrt using fun p => IsAlgClosed.exists_pow_nat_eq
    (H.φ₀ (((pi p : 𝓞 H.K) : H.K) : H.E) / H.φ₀ (H.conj (((pi p : 𝓞 H.K) : H.K) : H.E)))
    (n := 2 * classNumber H.K) (Nat.mul_pos two_pos (classNumber_pos H.K))
  exact ⟨⟨pp, hpp, pi, fun p _ _ => hpi p, ga, hga, rt, fun p _ _ => hrt p⟩⟩
