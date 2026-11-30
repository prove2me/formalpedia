-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.cc_d_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:07:51.47715+00:00
-- url     : https://prove2.me/submissions/174918df-3aa5-46db-8915-8fa371d87f06

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Theorems.hex_85.hex_1a.Thm_PositivityTheory_HtPt_Ca_cc_ev
import Theorems.hex_ee.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_C
import Theorems.hex_95.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_C
import Theorems.hex_17.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
private theorem ev_sub_lemma_2 {σ : Type} (g : MvPowerSeries σ R) (hg : constantCoeff g = 0) :
    (1 : ℕ∞) ≤ g.order := by
  refine le_order fun e he => ?_
  have h0 : e.degree = 0 := by
    norm_cast at he
    omega
  rw [(Finsupp.degree_eq_zero_iff e).mp h0, coeff_zero_eq_constantCoeff_apply, hg]
private theorem cc_d_ev_lemma {m n : ℕ} {a : Fin m → Pt R n d} (ha : ZZ a) (g : PS R m d) :
    ev a g = substAlgHom (ev_sub_lemma ha) g := by
  rw [substAlgHom_apply]
  rfl
private theorem cc_d_ev_lemma_2 {m n : ℕ} {a : Fin m → Pt R n d} (ha : ZZ a) (t : Fin n × Fin d)
    (P : MvPolynomial (Fin m × Fin d) R) :
    pderiv R t (ev a (P : PS R m d)) =
      ∑ p : Fin m × Fin d, ev a (pderiv R p (P : PS R m d)) * pderiv R t (a p.1 p.2) := by
  classical
  simp only [cc_d_ev_lemma ha]
  induction P using MvPolynomial.induction_on
  next r =>
    rw [MvPolynomial.coe_C, ← cc_d_ev_lemma ha, ev_C, pderiv_C]
    simp [-coe_substAlgHom, -substAlgHom_apply]
  next p q hp hq =>
    simp only [MvPolynomial.coe_add, map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  next p k hp =>
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, substAlgHom_X, Derivation.leibniz,
      smul_eq_mul, hp, map_add, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib]
    simp [apply_ite, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm, -coe_substAlgHom,
      -substAlgHom_apply]
private theorem cc_d_ev_lemma_3 {m n : ℕ} {a : Fin m → Pt R n d} (ha : ZZ a) {K : ℕ} {g : PS R m d}
    (hg : ∀ e : Fin m × Fin d →₀ ℕ, e.degree < K → coeff e g = 0) :
    ∀ e : Fin n × Fin d →₀ ℕ, e.degree < K → coeff e (ev a g) = 0 := by
  intro e he
  apply coeff_of_lt_order
  have h1 : (1 : ℕ∞) ≤ ⨅ p : Fin m × Fin d, (a p.1 p.2).order :=
    le_iInf fun p => ev_sub_lemma_2 _ (ha p.1 p.2)
  have h2 : (K : ℕ∞) ≤ g.order := le_order fun x hx => hg x (by exact_mod_cast hx)
  calc (e.degree : ℕ∞) < K := by exact_mod_cast he
    _ = 1 * K := (one_mul _).symm
    _ ≤ (⨅ p : Fin m × Fin d, (a p.1 p.2).order) * g.order := mul_le_mul' h1 h2
    _ ≤ (ev a g).order := le_order_subst (ev_sub_lemma ha) g
private theorem cc_d_ev_lemma_4 {m n : ℕ} {a : Fin m → Pt R n d} (ha : ZZ a) (t : Fin n × Fin d)
    (f : PS R m d) :
    pderiv R t (ev a f) = ∑ p : Fin m × Fin d, ev a (pderiv R p f) * pderiv R t (a p.1 p.2) := by
  ext e
  have hh : ∀ x : Fin m × Fin d →₀ ℕ, x.degree < e.degree + 2 →
      coeff x (f - ((truncTotal (e.degree + 2) f : MvPolynomial (Fin m × Fin d) R) : PS R m d)) = 0 := by
    intro x hx
    rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hx, sub_self]
  set P : MvPolynomial (Fin m × Fin d) R := truncTotal (e.degree + 2) f with hP
  have hL : coeff e (pderiv R t (ev a (f - (P : PS R m d)))) = 0 := by
    rw [coeff_pderiv, cc_d_ev_lemma_3 ha hh _ ?_, zero_mul]
    simp [map_add, Finsupp.degree_single]
  have hR : coeff e (∑ p : Fin m × Fin d,
      ev a (pderiv R p (f - (P : PS R m d))) * pderiv R t (a p.1 p.2)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hdeg : x.1.degree ≤ e.degree := by
      rw [← hx']
      simp [map_add]
    rw [cc_d_ev_lemma_3 ha (K := e.degree + 1) ?_ x.1 (by omega), zero_mul]
    intro y hy
    rw [coeff_pderiv, hh _ (by simp [map_add, Finsupp.degree_single]; omega), zero_mul]
  have lin1 : pderiv R t (ev a f) = pderiv R t (ev a (P : PS R m d)) + pderiv R t (ev a (f - P)) := by
    rw [← map_add, ← ev_add a ha, add_sub_cancel]
  have lin2 : (∑ p : Fin m × Fin d, ev a (pderiv R p f) * pderiv R t (a p.1 p.2)) =
      (∑ p : Fin m × Fin d, ev a (pderiv R p (P : PS R m d)) * pderiv R t (a p.1 p.2)) +
      ∑ p : Fin m × Fin d, ev a (pderiv R p (f - (P : PS R m d))) * pderiv R t (a p.1 p.2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← add_mul, ← ev_add a ha, ← map_add, add_sub_cancel]
  rw [lin1, lin2, map_add, map_add, hL, hR, cc_d_ev_lemma_2 ha t P]
end PositivityTheory.HtPt.Ca
end
end

set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution {m n : ℕ} {a : Fin m → Pt R n d} (ha : ZZ a) (t : Fin n × Fin d) (f : PS R m d) :
    constantCoeff (pderiv R t (ev a f)) =
      ∑ p : Fin m × Fin d, constantCoeff (pderiv R p f) * constantCoeff (pderiv R t (a p.1 p.2)) := by
  rw [cc_d_ev_lemma_4 ha t f, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, cc_ev ha]
end PositivityTheory.HtPt.Ca
