-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.concrete_dictionary_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:17:58.909711+00:00
-- url     : https://prove2.me/submissions/edf929b2-ca8e-4481-95eb-01e84ede864d

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Theorems.hex_a3.hex_3d.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_brk_const
import Theorems.hex_f1.hex_14.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_brk_hasSubst
import Theorems.hex_0a.hex_81.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_const_subst
import Theorems.hex_d9.hex_85.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_brk_comp
import Theorems.hex_96.hex_52.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_brk_factor
import Theorems.hex_9f.hex_4a.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_exists_prim
import Theorems.hex_41.hex_8e.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_inv_lemma
import Theorems.hex_64.hex_79.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_subst_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
open PowerSeries ConcreteDictionaryLemmas
namespace Formalism.IrreducibleCountingLemmas.WindowSums
theorem _root_.solution : DictConcrete := by
  intro l _ e s hes u q hq
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hs1 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · omega
    · exact h
  obtain ⟨ω₀, hω₀⟩ := exists_prim (l := l) e s hes
  have hcard := hω₀.card_nthRootsFinset
  have hμ : ∀ ω, ω ∈ Polynomial.nthRootsFinset s (1 : ℤ_[l]) ↔ ω ^ s = 1 :=
    fun ω => Polynomial.mem_nthRootsFinset hs1 1
  choose g hg hg0 using (brk_factor (l := l))

  have hb : ∃ ε : (PowerSeries ℤ_[l])ˣ, piP l s = (ε : PowerSeries ℤ_[l]) * X ^ s := by
    have hu : IsUnit (∏ ω ∈ Polynomial.nthRootsFinset s (1 : ℤ_[l]), g ω) := by
      rw [isUnit_iff_constantCoeff, map_prod]
      refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one ?_
      intro ω hω
      rw [hg0]
      exact IsUnit.of_pow_eq_one ((hμ ω).mp hω) hs1.ne'
    refine ⟨hu.unit, ?_⟩
    rw [IsUnit.unit_spec, piP, Finset.prod_congr rfl (fun ω _ => hg ω), Finset.prod_mul_distrib,
      Finset.prod_const, hcard, mul_comm]
  obtain ⟨ε, hε⟩ := hb
  have hXs : X ^ s = ((ε⁻¹ : (PowerSeries ℤ_[l])ˣ) : PowerSeries ℤ_[l]) * piP l s := by
    rw [hε, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨hcard, ⟨ε, hε⟩, ?_, ?_⟩
  ·
    have hs := brk_hasSubst (l : ℤ_[l])
    have hu1 : IsUnit (subst (brk l (l : ℤ_[l])) (ε : PowerSeries ℤ_[l])) := by
      rw [isUnit_iff_constantCoeff, const_subst _ _ (brk_const _), ← isUnit_iff_constantCoeff]
      exact ε.isUnit
    have hu : IsUnit (subst (brk l (l : ℤ_[l])) (ε : PowerSeries ℤ_[l]) *
        ((ε⁻¹ : (PowerSeries ℤ_[l])ˣ) : PowerSeries ℤ_[l])) := hu1.mul (ε⁻¹).isUnit
    refine ⟨hu.unit, ?_⟩
    rw [IsUnit.unit_spec]
    conv_lhs => rw [hε]
    rw [subst_mul hs, subst_pow hs, subst_X hs, ← hq, mul_pow, hXs]
    ring
  ·
    have hsu := brk_hasSubst u
    obtain ⟨T, hTdef⟩ : ∃ T, T = ∏ ω ∈ Polynomial.nthRootsFinset s (1 : ℤ_[l]),
      subst (brk l ω) (g u) := ⟨_, rfl⟩
    have h1 : subst (brk l u) (piP l s) = piP l s * T := by
      rw [piP, subst_prod _ hsu, hTdef, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ω _ => ?_
      have hsω := brk_hasSubst ω
      rw [brk_comp, mul_comm ω u, ← brk_comp u ω]
      conv_lhs => rw [hg u]
      rw [subst_mul hsω, subst_X hsω]
    have hT0 : constantCoeff T = u ^ s := by
      rw [hTdef, map_prod, Finset.prod_congr rfl
        (fun ω _ => (const_subst _ _ (brk_const ω)).trans (hg0 u)), Finset.prod_const, hcard]
    have hTinv : subst (brk l ω₀) T = T := by
      have hs0 := brk_hasSubst ω₀
      rw [hTdef, subst_prod _ hs0]
      have hstep : ∀ ω, subst (brk l ω₀) (subst (brk l ω) (g u)) =
          subst (brk l (ω * ω₀)) (g u) := by
        intro ω
        rw [subst_comp_subst_apply (brk_hasSubst ω) hs0, brk_comp]
      rw [Finset.prod_congr rfl (fun ω _ => hstep ω)]
      have h01 : ω₀ ^ s = 1 := hω₀.pow_eq_one
      have h02 : ω₀ * ω₀ ^ (s - 1) = 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hs1, h01]
      refine Finset.prod_nbij' (fun ω => ω * ω₀) (fun ω => ω * ω₀ ^ (s - 1)) ?_ ?_ ?_ ?_ ?_
      · intro ω hω
        rw [hμ] at hω ⊢
        rw [mul_pow, hω, h01, one_mul]
      · intro ω hω
        rw [hμ] at hω ⊢
        rw [mul_pow, hω, ← pow_mul, mul_comm (s - 1) s, pow_mul, h01, one_pow, one_mul]
      · intro ω _
        simp only [mul_assoc, h02, mul_one]
      · intro ω _
        simp only [mul_assoc, mul_comm (ω₀ ^ (s - 1)) ω₀, h02, mul_one]
      · intro ω _
        rfl
    obtain ⟨w, hw⟩ := inv_lemma s ω₀ hω₀ T hTinv
    rw [hT0] at hw
    refine ⟨((ε⁻¹ : (PowerSeries ℤ_[l])ˣ) : PowerSeries ℤ_[l]) * w, ?_⟩
    rw [h1]
    calc piP l s * T - C (u ^ s) * piP l s = piP l s * (T - C (u ^ s)) := by ring
      _ = piP l s * (X ^ s * w) := by rw [hw]
      _ = _ := by rw [hXs]; ring
end Formalism.IrreducibleCountingLemmas.WindowSums
