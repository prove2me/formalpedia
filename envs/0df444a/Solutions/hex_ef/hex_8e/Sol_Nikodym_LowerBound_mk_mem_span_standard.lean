-- Prove2me | solution 1 for Nikodym.LowerBound.mk_mem_span_standard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:45:48.779284+00:00
-- url     : https://prove2.me/submissions/2f579949-6b2b-4eb5-a865-54b17d4ae64b

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
section
namespace Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
private lemma degree_sub_lt_of_degree_eq {f g : MvPolynomial (Fin d) K}
    (hdeg : degLex.degree g = degLex.degree f)
    (hlc : degLex.leadingCoeff g = degLex.leadingCoeff f) (hfg : f - g ≠ 0) :
    degLex.degree (f - g) ≺[degLex] degLex.degree f := by
  refine lt_of_le_of_ne ?_ ?_
  · refine degree_sub_le.trans ?_
    rw [hdeg, sup_idem]
  · intro h
    have h' : degLex.degree (f - g) = degLex.degree f := degLex.toSyn.injective h
    have hmem := degLex.degree_mem_support hfg
    rw [h', mem_support_iff, coeff_sub] at hmem
    apply hmem
    simp only [leadingCoeff, hdeg] at hlc
    rw [hlc, sub_self]
private lemma totalDegree_le_of_degree_le {f g : MvPolynomial (Fin d) K}
    (h : degLex.degree g ≼[degLex] degLex.degree f) : g.totalDegree ≤ f.totalDegree :=
  degLex_totalDegree_monotone h
private lemma mk_smul_monomial (I : Ideal (MvPolynomial (Fin d) K)) (α : Fin d →₀ ℕ) (c : K) :
    Ideal.Quotient.mk I (monomial α c) = c • Ideal.Quotient.mk I (monomial α (1 : K)) := by
  rw [← Ideal.Quotient.mkₐ_eq_mk K, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
end Nikodym.LowerBound
end

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ)
    (f : MvPolynomial (Fin d) K) (hf : f.totalDegree ≤ t) :
    Ideal.Quotient.mk I f ∈ Submodule.span K
      ((fun α ↦ Ideal.Quotient.mk I (monomial α (1 : K))) ''
        {α ∈ standardExponents I | α.degree ≤ t}) := by
  set V := Submodule.span K
    ((fun α ↦ Ideal.Quotient.mk I (monomial α (1 : K))) ''
      {α ∈ standardExponents I | α.degree ≤ t}) with hV
  suffices H : ∀ s : (degLex : MonomialOrder (Fin d)).syn, ∀ f : MvPolynomial (Fin d) K,
      degLex.toSyn (degLex.degree f) = s → f.totalDegree ≤ t → Ideal.Quotient.mk I f ∈ V from
    H _ f rfl hf
  intro s
  induction s using WellFoundedLT.induction with
  | ind s ih =>
  intro f hs hft
  by_cases hf0 : f = 0
  · rw [hf0, map_zero]
    exact V.zero_mem
  -- the leading exponent and coefficient of `f`
  set α := degLex.degree f with hα
  have hαdeg : α.degree = f.totalDegree := degree_degLexDegree
  by_cases hαI : α ∈ leadingExponents I
  · -- cancel against an element of `I` with the same leading exponent
    obtain ⟨g, hgI, hg0, hgα⟩ := hαI
    set r : K := degLex.leadingCoeff f / degLex.leadingCoeff g with hr
    have hr0 : r ≠ 0 := div_ne_zero (leadingCoeff_ne_zero_iff.mpr hf0)
      (leadingCoeff_ne_zero_iff.mpr hg0)
    have hC0 : (C r : MvPolynomial (Fin d) K) ≠ 0 := by
      rw [Ne, C_eq_zero]
      exact hr0
    have hdeg : degLex.degree (C r * g) = degLex.degree f := by
      rw [degree_mul hC0 hg0, degree_C, zero_add, hgα]
    have hlc : degLex.leadingCoeff (C r * g) = degLex.leadingCoeff f := by
      rw [leadingCoeff_mul, leadingCoeff_C, hr,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero_iff.mpr hg0)]
    have hmk : Ideal.Quotient.mk I f = Ideal.Quotient.mk I (f - C r * g) := by
      rw [Ideal.Quotient.eq, sub_sub_cancel]
      exact I.mul_mem_left _ hgI
    rw [hmk]
    by_cases hfg : f - C r * g = 0
    · rw [hfg, map_zero]
      exact V.zero_mem
    have hlt := degree_sub_lt_of_degree_eq hdeg hlc hfg
    exact ih _ (hs ▸ hlt) _ rfl ((totalDegree_le_of_degree_le hlt.le).trans hft)
  · -- the leading exponent is standard: cancel against the standard monomial `X^α`
    have hαS : α ∈ standardExponents I := hαI
    have hmono : Ideal.Quotient.mk I (monomial α (1 : K)) ∈ V :=
      Submodule.subset_span ⟨α, ⟨hαS, hαdeg ▸ hft⟩, rfl⟩
    have hsplit : f = (f - degLex.leadingTerm f) + degLex.leadingTerm f := (sub_add_cancel _ _).symm
    have hLT : Ideal.Quotient.mk I (degLex.leadingTerm f) ∈ V := by
      rw [leadingTerm, mk_smul_monomial]
      exact V.smul_mem _ hmono
    rw [hsplit, map_add]
    refine V.add_mem ?_ hLT
    by_cases hfg : f - degLex.leadingTerm f = 0
    · rw [hfg, map_zero]
      exact V.zero_mem
    have hlt : degLex.degree (f - degLex.leadingTerm f) ≺[degLex] degLex.degree f :=
      degree_sub_leadingTerm_lt_degree (degree_ne_zero_of_sub_leadingTerm_ne_zero hfg)
    exact ih _ (hs ▸ hlt) _ rfl ((totalDegree_le_of_degree_le hlt.le).trans hft)
end Nikodym.LowerBound
