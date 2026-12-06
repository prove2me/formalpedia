-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ShortTriv.short_bound_of_trivAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:33:05.893169+00:00
-- url     : https://prove2.me/submissions/75a50520-e8ed-4160-91e9-fb46a723fdd0

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_79.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIdem
import Definitions.hex_70.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ChartValJ
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_c1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueNormalisedPullbackRationalNorm
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueSymmetricTranslateOddLevel
import Definitions.hex_d0.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslateMulOfCoprimeOrders
import Definitions.hex_34.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackCommutesSymmetricTranslations
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_81.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueTranslatedProductValuationBoundStatement
import Definitions.hex_87.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsotropicGroupPrimaryDecompositionStatement
import Definitions.hex_19.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LatticeTrivialAtPrimeIndicesAndUnitsStatement
import Definitions.hex_99.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortBoundOfTrivAt
import Theorems.hex_98.hex_ca.Thm_GlobalTheory_PlaceInt_ShortTriv_isUUOver_of_mul
import Theorems.hex_54.hex_1b.Thm_GlobalTheory_PlaceInt_ShortTriv_isUnit_of_coprime
import Theorems.hex_8e.hex_8b.Thm_GlobalTheory_PlaceInt_ShortTriv_le_nval_sum
import Theorems.hex_4a.hex_45.Thm_GlobalTheory_PlaceInt_ShortTriv_pow_eq_one_of_trivAt
import Theorems.hex_5c.hex_cb.Thm_GlobalTheory_PlaceInt_ShortTriv_sqN_eq_of_isUUOver
import Theorems.hex_62.hex_de.Thm_GlobalTheory_PlaceInt_ShortTriv_vV_inv_eq_zero
import Theorems.hex_c8.hex_a1.Thm_GlobalTheory_PlaceInt_ShortTriv_vV_natCast
import Theorems.hex_67.hex_db.Thm_GlobalTheory_T_harmonicValue_translated_product_valuation_bound
import Theorems.hex_c1.hex_d9.Thm_GlobalTheory_T_isotropic_group_primary_decomposition
import Theorems.hex_20.hex_2a.Thm_GlobalTheory_T_lattice_trivial_at_prime_indices_and_units
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ShortTriv
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), Good3 C → ∀ nab : NabV Xo c, IsNab Xo c nab → ∀ (e : ℕ) (ρ : ℝ) (w : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), 0 < e → ChBound C e ρ w n → ∀ (ℓ : ℕ), ℓ.Prime → ¬ IsUnit (ℓ : T.V) → ∀ (Λ : GenLat E n) (N M : ℕ), Λ.Unimod → Λ.LevOK N M → ∀ (β : c.F), β ≠ 0 → BetaIs (Dw := Dw) c Λ β → ∀ P : MvPolynomial (LtN Dw n) c.F, P ∈ harmL c Λ w → ∀ (z : Fin (Λ.zCard N (Dw.p + Dw.q)) → Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G)) (tp : Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G)) (F : Fin (Λ.zCard N (Dw.p + Dw.q)) → Fin n → LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((N : ℤ) ^ 2) (ptO Xo (xOf y)))), (∀ i, InZh Xo Λ N (z i)) → GeoInj Xo (xOf y) z → (∀ b, tp b ^ (N ^ 2) = 1) → (∀ i b, IsUUOver Xo.univ.t.G Xo.univ.t.PP N (sOf1 y) (z i b) (tp b) (F i b)) → Λ.TrivAt ℓ → ∀ (n' A Bn j : ℕ) (α β₀ : 𝓞 E), Nat.Coprime n' ℓ → (N : 𝓞 E) = β₀ * α * n' → α * H.bar α = (A : 𝓞 E) → β₀ * H.bar β₀ = (Bn : 𝓞 E) → A * Bn = ℓ ^ j → (∀ b, (tp b ≫ Xo.univ.t.act.act β₀) ^ (n' ^ 2 * A) = 1) → letI := io.toAlgebra; ((-ρ : ℝ) : EReal) ≤ nval T.V e (io (nrm Dw c w α * (β⁻¹ * ((Λ.mIdx N (Dw.p + Dw.q) : c.F))⁻¹ * ((N : c.F) ^ P.totalDegree)⁻¹)) * ∑ i, hv Xo c nab y.1 (N ^ 2) (fun b => sqN Xo N (F i b)) P) := by
  intro E iF iN iC H Dw l Xo c iS hst T io y C hC nab hnab e ρ w n he hCB ℓ hℓ hl Λ N M hU hL β hβ0 hβ P hP z tp F hz hgi htp hF hΛ n' A Bn j α β₀ hn' hN hA hBn hAB htpβ
  letI := io.toAlgebra
  have vV_mul : ∀ {u z : T.Fr}, u ≠ 0 → z ≠ 0 → vV T.V u = 0 → vV T.V (u * z) = vV T.V z := by
    intro u z hu0 hz hu
    unfold vV at hu ⊢
    rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hu0) ((Valuation.ne_zero_iff _).2 hz)]
    linarith
  have nval_mul : ∀ {u : T.Fr} (z : T.Fr), u ≠ 0 → vV T.V u = 0 → nval T.V e (u * z) = nval T.V e z := by
    intro u z hu0 hu
    by_cases hz : z = 0
    · rw [hz, mul_zero]
    · unfold nval
      rw [if_neg (mul_ne_zero hu0 hz), if_neg hz, vV_mul hu0 hz hu]
  have hNodd : Odd N := hL.1
  obtain ⟨J, J', iJ, iJ', a, a', σ, hinj, ha, ⟨m, hm, ha'⟩, hz', hcard⟩ :=
    GlobalTheory.T.isotropic_group_primary_decomposition E H Dw l Xo T.Fr (xOf y) n Λ N M ℓ hU hL hℓ z hz hgi
  obtain ⟨hfac, hmne, hrest⟩ := GlobalTheory.T.lattice_trivial_at_prime_indices_and_units E H Dw l c n Λ N M ℓ hU hL hℓ hΛ
  obtain ⟨hβv, hFFV⟩ := hrest T io hl
  obtain ⟨j₀⟩ : Nonempty J := Fintype.card_pos_iff.1 (by rw [hcard]; exact pow_pos hℓ.pos _)
  have hell : ∀ i b, ∃ k : ℕ, a i b ^ (ℓ ^ k) = 1 := fun i => ((ha (a i)).1 ⟨i, rfl⟩).2
  have haN : ∀ i b, a i b ^ N = 1 := by
    intro i b
    obtain ⟨k, hk⟩ := hell i b
    exact pow_eq_one_of_trivAt Xo hΛ ((ha (a i)).1 ⟨i, rfl⟩).1 b hk
  have hUU : ∀ i i' b, IsUUOver Xo.univ.t.G Xo.univ.t.PP N (sOf1 y) (a' i' b) (tp b) (F (σ (i, i')) b) := by
    intro i i' b
    obtain ⟨k, hk⟩ := hell i b
    have h := hF (σ (i, i')) b
    rw [hz' i i' b] at h
    exact isUUOver_of_mul Xo hNodd (sOf1 y) (a i b) (a' i' b) (tp b) (haN i b) (ha' i' b).2 (htp b)
      (Nat.Coprime.pow_right k hm) hk (ha' i' b).1 _ h
  have hG : ∀ i i', hv Xo c nab y.1 (N ^ 2) (fun b => sqN Xo N (F (σ (i, i')) b)) P =
      hv Xo c nab y.1 (N ^ 2) (fun b => sqN Xo N (F (σ (j₀, i')) b)) P := by
    intro i i'
    rw [show (fun b => sqN Xo N (F (σ (i, i')) b)) = (fun b => sqN Xo N (F (σ (j₀, i')) b)) from
      funext fun b => sqN_eq_of_isUUOver Xo hNodd (sOf1 y) (a' i' b) (tp b) (ha' i' b).2 (htp b) _ _
        (hUU i i' b) (hUU j₀ i' b)]
  have hsum : (∑ i, hv Xo c nab y.1 (N ^ 2) (fun b => sqN Xo N (F i b)) P) =
      (Fintype.card J : T.Fr) * ∑ i', hv Xo c nab y.1 (N ^ 2) (fun b => sqN Xo N (F (σ (j₀, i')) b)) P := by
    rw [← Equiv.sum_comp σ, Fintype.sum_prod_type]
    simp only [hG]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN2 : N ^ 2 = ℓ ^ j * n' ^ 2 := by
    have hb : ∀ k : ℕ, H.bar (k : 𝓞 E) = k := fun k => map_natCast _ k
    have h2 : ((N ^ 2 : ℕ) : 𝓞 E) = ((ℓ ^ j * n' ^ 2 : ℕ) : 𝓞 E) := by
      calc ((N ^ 2 : ℕ) : 𝓞 E) = (N : 𝓞 E) * H.bar (N : 𝓞 E) := by rw [hb]; push_cast; ring
        _ = (β₀ * H.bar β₀) * (α * H.bar α) * ((n' : 𝓞 E) * H.bar (n' : 𝓞 E)) := by
          rw [hN]; simp only [map_mul]; ring
        _ = ((ℓ ^ j * n' ^ 2 : ℕ) : 𝓞 E) := by
          rw [hA, hBn, hb, ← hAB]; push_cast; ring
    exact_mod_cast h2
  have ha'n : ∀ i' b, a' i' b ^ (n' ^ 2) = 1 := by
    intro i' b
    have h1 : a' i' b ^ (n' ^ 2 * ℓ ^ j) = 1 := by
      rw [show n' ^ 2 * ℓ ^ j = N ^ 2 by rw [hN2]; ring]; exact (ha' i' b).2
    have hg := pow_gcd_eq_one.2 ⟨h1, (ha' i' b).1⟩
    rw [Nat.Coprime.gcd_mul_right_cancel (n' ^ 2) (Nat.Coprime.pow_left j hm.symm)] at hg
    obtain ⟨d, hd⟩ := Nat.gcd_dvd_left (n' ^ 2) m
    rw [hd, pow_mul, hg, one_pow]
  have hterm : ∀ i', ((-ρ : ℝ) : EReal) ≤ nval T.V e (io (nrm Dw c w α * ((N : c.F) ^ P.totalDegree)⁻¹) *
      hv Xo c nab y.1 (N ^ 2) (fun b => sqN Xo N (F (σ (j₀, i')) b)) P) := by
    intro i'
    refine GlobalTheory.T.harmonicValue_translated_product_valuation_bound E H Dw l Xo c hst T io y C hC nab hnab e ρ w n he hCB N n' A Bn α β₀ hNodd hN hA hBn
      (isUnit_of_coprime T hn' hl) (a' i') tp (fun b => F (σ (j₀, i')) b) ?_ P hP.1 (hFFV w P hP)
    intro b
    refine ⟨(ha' i' b).2, htp b, ?_, htpβ b, hUU j₀ i' b⟩
    have := Xo.univ.t.act.hom (α * β₀)
    rw [← MonObj.pow_comp, ha'n i' b]
    have h0 := MonObj.pow_comp (a' i' b) 0 (Xo.univ.t.act.act (α * β₀))
    simpa using h0
  obtain ⟨v, hvd⟩ : ∃ v, v = (Λ.mIdx N (Dw.p + Dw.q)).factorization ℓ := ⟨_, rfl⟩
  obtain ⟨mc, hmc⟩ : ∃ mc, mc = Λ.mIdx N (Dw.p + Dw.q) / ℓ ^ v := ⟨_, rfl⟩
  have hsplit : ℓ ^ v * mc = Λ.mIdx N (Dw.p + Dw.q) := by
    rw [hmc, hvd]; exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have hcop : Nat.Coprime mc ℓ := by rw [hmc, hvd]; exact (Nat.coprime_ordCompl hℓ hmne).symm
  have hmc0 : mc ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsplit; exact hmne hsplit.symm
  have hcardJ : Fintype.card J = ℓ ^ v := by rw [hcard, hfac, hvd]
  have hkey : io (β⁻¹ * ((Λ.mIdx N (Dw.p + Dw.q) : c.F))⁻¹ * ((Fintype.card J : ℕ) : c.F)) =
      (io β)⁻¹ * ((mc : ℕ) : T.Fr)⁻¹ := by
    have : β⁻¹ * ((Λ.mIdx N (Dw.p + Dw.q) : c.F))⁻¹ * ((Fintype.card J : ℕ) : c.F) = β⁻¹ * ((mc : ℕ) : c.F)⁻¹ := by
      rw [hcardJ, ← hsplit]
      push_cast
      have h1 : ((ℓ : ℕ) : c.F) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.2 hℓ.ne_zero)
      rw [mul_inv, _root_.mul_assoc β⁻¹]
      congr 1
      rw [_root_.mul_assoc, _root_.mul_comm ((mc : c.F))⁻¹, ← _root_.mul_assoc, inv_mul_cancel₀ h1, _root_.one_mul]
    rw [this, map_mul, map_inv₀, map_inv₀, map_natCast]
  have hprod : io (nrm Dw c w α * (β⁻¹ * ((Λ.mIdx N (Dw.p + Dw.q) : c.F))⁻¹ * ((N : c.F) ^ P.totalDegree)⁻¹)) *
      ((Fintype.card J : T.Fr) * ∑ i', hv Xo c nab y.1 (N ^ 2) (fun b => sqN Xo N (F (σ (j₀, i')) b)) P) =
      io (β⁻¹ * ((Λ.mIdx N (Dw.p + Dw.q) : c.F))⁻¹ * ((Fintype.card J : ℕ) : c.F)) *
        ∑ i', io (nrm Dw c w α * ((N : c.F) ^ P.totalDegree)⁻¹) *
          hv Xo c nab y.1 (N ^ 2) (fun b => sqN Xo N (F (σ (j₀, i')) b)) P := by
    rw [← Finset.mul_sum]; simp only [map_mul, map_natCast]; ring
  have hu0 : (io β)⁻¹ * ((mc : ℕ) : T.Fr)⁻¹ ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero ((map_ne_zero io).2 hβ0)) (inv_ne_zero ?_)
    rw [← map_natCast io]; exact (map_ne_zero io).2 (Nat.cast_ne_zero.2 hmc0)
  have hu : vV T.V ((io β)⁻¹ * ((mc : ℕ) : T.Fr)⁻¹) = 0 := by
    have h1 : vV T.V (io β)⁻¹ = 0 := vV_inv_eq_zero T (hβv β hβ0 hβ)
    have h2 : vV T.V ((mc : ℕ) : T.Fr)⁻¹ = 0 := vV_inv_eq_zero T (vV_natCast T (isUnit_of_coprime T hcop hl))
    rw [vV_mul (inv_ne_zero ((map_ne_zero io).2 hβ0)) (right_ne_zero_of_mul hu0) h1, h2]
  rw [hsum, hprod, hkey, nval_mul _ hu0 hu]
  exact le_nval_sum T Finset.univ e _ _ (fun i' _ => hterm i')
