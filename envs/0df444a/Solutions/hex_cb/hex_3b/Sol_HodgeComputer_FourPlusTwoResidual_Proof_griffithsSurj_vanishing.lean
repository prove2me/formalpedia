-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:25:14.620386+00:00
-- url     : https://prove2.me/submissions/b95bbf91-ff42-4e69-ba53-e0fd4ebea918

import Definitions.hex_e0.hex_d3.Def_HodgeComputerFPT_GriffithsSurj_EulerAPI

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section VanishingProofs

variable {K : Type u} [Field K] [CharZero K]
variable (H : Poly4 K) (hH : H.IsHomogeneous 6)

omit [CharZero K] in
private lemma twistedDiff_invH_rem {L : Type u} [CommRing L] [Algebra K L]
    (t : L) (k : ℕ) (dh x : DeRhamAlg K L) :
    (((-((k : K) • t ^ (k + 1))) • dh) * x) +
        (3 : K)⁻¹ • ((t • dh) * (algebraMap L (DeRhamAlg K L) (t ^ k) * x)) =
      t ^ (k + 1) • (((3 : K)⁻¹ - (k : K)) • (dh * x)) := by
  rw [← Algebra.smul_def, neg_smul, sub_smul, smul_sub, neg_mul, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← pow_succ', smul_comm (3 : K)⁻¹ (t ^ (k + 1)),
      smul_assoc (k : K), smul_comm (k : K) (t ^ (k + 1))]
  abel

omit [CharZero K] in
private lemma mem_boundaries_of_sub_d_mem {C : KComplex.{u, u} K} (n : ℤ)
    (ω : C.obj (n + 1)) (η : C.obj n)
    (h : ω - C.d n η ∈ C.boundaries (n + 1)) :
    ω ∈ C.boundaries (n + 1) := by
  obtain ⟨η', hη'⟩ := (KComplex.mem_boundaries_succ_iff C n (ω - C.d n η)).mp h
  refine (KComplex.mem_boundaries_succ_iff C n ω).mpr ⟨η' + η, ?_⟩
  rw [map_add, hη', sub_add_cancel]

private lemma twistedDiff_invH_pow_polyForm (m : ℕ) (β : DeRhamAlg K (Poly4 K)) :
    deRhamTotalDiff K (PolyLoc H) ((invH H) ^ (m + 1) • deRhamAlgMap (toPolyLoc H) β) +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) *
        ((invH H) ^ (m + 1) • deRhamAlgMap (toPolyLoc H) β)) =
    (invH H) ^ (m + 2) • deRhamAlgMap (toPolyLoc H)
      (H • deRhamTotalDiff K (Poly4 K) β +
        ((3 : K)⁻¹ - ((m + 1 : ℕ) : K)) •
          (ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β)) := by
  rw [Algebra.smul_def, deRhamTotalDiff_mul, AlgHom.commutes (deRhamParity K (PolyLoc H)),
      deRhamTotalDiff_invH_pow, ← deRhamAlgMap_totalDiff, map_add, smul_add]
  have ht1 : (invH H) ^ (m + 2) • deRhamAlgMap (toPolyLoc H) (H • deRhamTotalDiff K (Poly4 K) β) =
      algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H ^ (m + 1)) *
        deRhamAlgMap (toPolyLoc H) (deRhamTotalDiff K (Poly4 K) β) := by
    rw [Algebra.smul_def, Algebra.smul_def H, map_mul, deRhamAlgMap_algebraMap, ← mul_assoc,
        ← map_mul, pow_succ, mul_assoc, invH_mul_toPolyLoc_H, mul_one]
  rw [ht1, add_comm _ (algebraMap _ _ _ * deRhamAlgMap _ (deRhamTotalDiff _ _ _)), add_assoc]
  congr 1
  have hrhs : (invH H) ^ (m + 2) • deRhamAlgMap (toPolyLoc H)
        (((3 : K)⁻¹ - ((m + 1 : ℕ) : K)) • (ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β)) =
      (invH H) ^ (m + 2) • (((3 : K)⁻¹ - ((m + 1 : ℕ) : K)) •
        (ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H)) * deRhamAlgMap (toPolyLoc H) β)) := by
    congr 1
    rw [map_smul (deRhamAlgMap (toPolyLoc H)), map_mul (deRhamAlgMap (toPolyLoc H)), deRhamAlgMap_ι, kaehlerMap_D]
  exact (twistedDiff_invH_rem (K := K) (invH H) (m + 1)
    (ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H)))
    (deRhamAlgMap (toPolyLoc H) β)).trans hrhs.symm

private lemma twistedDiff_invH_pow_scaled (m' : ℕ) (lam : K)
    (hlam_mul : lam * ((3 : K)⁻¹ - ((m' + 1 : ℕ) : K)) = 1) (ν : DeRhamAlg K (Poly4 K)) :
    deRhamTotalDiff K (PolyLoc H) ((invH H) ^ (m' + 1) • deRhamAlgMap (toPolyLoc H) (lam • ν)) +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) *
        ((invH H) ^ (m' + 1) • deRhamAlgMap (toPolyLoc H) (lam • ν))) =
    (invH H) ^ (m' + 1) • deRhamAlgMap (toPolyLoc H) (lam • deRhamTotalDiff K (Poly4 K) ν) +
      (invH H) ^ (m' + 2) • deRhamAlgMap (toPolyLoc H)
        (ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ν) := by
  rw [twistedDiff_invH_pow_polyForm H m' (lam • ν), map_add, smul_add]
  congr 1
  · rw [Algebra.smul_def H, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def,
        smul_smul, pow_succ, mul_assoc, invH_mul_toPolyLoc_H, mul_one, map_smul]
  · rw [mul_smul_comm, smul_smul, mul_comm _ lam, hlam_mul, one_smul]

omit [CharZero K] in
private lemma invH_smul_cancel_abstract {L : Type u} [CommRing L] [Algebra K L]
    (t h : L) (hth : t * h = 1) (n : ℕ) (c : K) (x : DeRhamAlg K L) :
    t ^ (n + 1) • (c • (h • x)) = t ^ n • (c • x) := by
  rw [smul_comm (t ^ (n + 1)) c, smul_smul, pow_succ, mul_assoc, hth, mul_one, smul_comm c]

private lemma twistedWtNegTwo_step_eq (m' q' : ℕ) (c lam : K)
    (ω : wtNegTwoSub H hH (q' + 1)) (β μ : deRhamModule K (Poly4 K) (q' + 1))
    (ν : deRhamModule K (Poly4 K) q')
    (h1 : ω.1.1 = (invH H) ^ (m' + 2) • deRhamAlgMap (toPolyLoc H) β.1)
    (hν_eq : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ν.1 =
      β.1 - c • (H • μ.1))
    (dη : wtNegTwoSub H hH (q' + 1))
    (hdη_eq : dη.1.1 = (invH H) ^ (m' + 1) • deRhamAlgMap (toPolyLoc H) (lam • deRhamTotalDiff K (Poly4 K) ν.1) +
      (invH H) ^ (m' + 2) • deRhamAlgMap (toPolyLoc H)
        (ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ν.1)) :
    (ω - dη).1.1 = (invH H) ^ (m' + 1) •
      deRhamAlgMap (toPolyLoc H) (c • μ - lam • deRhamDiff K (Poly4 K) q' ν).1 := by
  have hβ_decomp : β.1 = c • (H • μ.1) +
      ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ν.1 := by
    have hrem_def : β.1 - c • (H • μ.1) =
        ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ν.1 := hν_eq.symm
    rw [← hrem_def]; abel
  have hω'_sub : (ω - dη).1.1 = ω.1.1 - dη.1.1 := rfl
  have hβ'_sub : (c • μ - lam • deRhamDiff K (Poly4 K) q' ν).1 =
      c • μ.1 - lam • deRhamTotalDiff K (Poly4 K) ν.1 := rfl
  have hcH : (invH H) ^ (m' + 2) • deRhamAlgMap (toPolyLoc H) (c • (H • μ.1)) =
      (invH H) ^ (m' + 1) • deRhamAlgMap (toPolyLoc H) (c • μ.1) := by
    rw [map_smul, Algebra.smul_def H, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def,
        map_smul]
    exact invH_smul_cancel_abstract (invH H) (toPolyLoc H H) (invH_mul_toPolyLoc_H H) (m' + 1) c _
  rw [hω'_sub, hβ'_sub, h1, hβ_decomp, map_add, smul_add, hcH, hdη_eq, map_sub, smul_sub]
  abel

private lemma twistedWtNegTwo_cocycle_dH_beta (hH_ne : H ≠ 0) {q m : ℕ}
    (ω : wtNegTwoSub H hH q) (β : deRhamModule K (Poly4 K) q)
    (hcyc : (twistedWtNegTwoComplex H hH).d (Int.ofNat q) ω = 0)
    (h1 : ω.1.1 = (invH H) ^ (m + 1) • deRhamAlgMap (toPolyLoc H) β.1) :
    let c : K := 3 / (3 * ((m + 1 : ℕ) : K) - 1)
    ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β.1 =
      c • (H • deRhamTotalDiff K (Poly4 K) β.1) ∧
    ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) *
      (deRhamDiff K (Poly4 K) q β).1 = 0 := by
  have hinj := deRhamAlgMap_toPolyLoc_injective H hH_ne
  have hd_val : deRhamTotalDiff K (PolyLoc H) ω.1.1 +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * ω.1.1) = 0 :=
    congrArg (fun t : wtNegTwoSub H hH (q + 1) => t.1.1) hcyc
  have hpoly_eq : H • deRhamTotalDiff K (Poly4 K) β.1 +
      ((3 : K)⁻¹ - ((m + 1 : ℕ) : K)) •
        (ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β.1) = 0 := by
    apply hinj
    rw [map_zero]
    have hmul := congrArg (fun z : DeRhamAlg K (PolyLoc H) => (toPolyLoc H H) ^ (m + 2) • z) hd_val
    rw [smul_zero] at hmul
    have hrew := twistedDiff_invH_pow_polyForm H m β.1
    rw [← h1] at hrew
    rw [hrew, smul_smul, ← mul_pow, toPolyLoc_H_mul_invH, one_pow, one_smul] at hmul
    exact hmul
  have hden_ne : (3 * ((m + 1 : ℕ) : K) - 1) ≠ 0 := by
    have hpos : (0 : ℤ) < 3 * ((m + 1 : ℕ) : ℤ) - 1 := by omega
    have hne : (3 * ((m + 1 : ℕ) : ℤ) - 1 : ℤ) ≠ 0 := ne_of_gt hpos
    exact_mod_cast hne
  let c : K := 3 / (3 * ((m + 1 : ℕ) : K) - 1)
  have hc_ne : c ≠ 0 := div_ne_zero (by norm_num) hden_ne
  have hc_mul : c * ((3 : K)⁻¹ - ((m + 1 : ℕ) : K)) = -1 := by
    dsimp only [c]; field_simp [hden_ne]; ring
  have hdH_β : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * β.1 =
      c • (H • deRhamTotalDiff K (Poly4 K) β.1) := by
    have hsc := congrArg (c • ·) hpoly_eq
    rw [smul_zero, smul_add, smul_smul, hc_mul, neg_one_smul] at hsc
    have hneg := eq_neg_of_add_eq_zero_right hsc
    simpa using congrArg Neg.neg hneg
  refine ⟨hdH_β, ?_⟩
  have h0 : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) *
      (c • (H • deRhamTotalDiff K (Poly4 K) β.1)) = 0 := by
    rw [← hdH_β, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  rw [mul_smul_comm, mul_smul_comm] at h0
  have h1' : H • (ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) *
      deRhamTotalDiff K (Poly4 K) β.1) = 0 := by
    have := congrArg (c⁻¹ • ·) h0
    rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul, smul_zero] at this
  apply hinj
  rw [map_zero]
  have h2 := congrArg (fun z => invH H • deRhamAlgMap (toPolyLoc H) z) h1'
  rw [map_zero, smul_zero, Algebra.smul_def H, map_mul, deRhamAlgMap_algebraMap,
      ← Algebra.smul_def, smul_smul, invH_mul_toPolyLoc_H, one_smul] at h2
  exact h2

/-- **Vanishing of `H^q(C•)` for `q ∈ {0, 1, 2}`** by downward pole-order induction using
`dH_wedge_exact_homog`! -/
theorem twistedWtNegTwo_H_subsingleton (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H))
    {q : ℕ} (hq : q < 3) :
    Subsingleton ((twistedWtNegTwoComplex H hH).H (Int.ofNat q)) := by
  have hH_ne : H ≠ 0 := smooth_H_ne_zero hH D hpow
  obtain ⟨hex0, hexpos⟩ := dH_wedge_exact_homog H hH D hpow
  rw [KComplex.H_subsingleton_iff]
  intro ω hω_cyc
  obtain ⟨k, β, hβ, hω_eq⟩ := ω.2
  suffices hind : ∀ (k : ℕ) (ω : wtNegTwoSub H hH q) (β : deRhamModule K (Poly4 K) q),
      (twistedWtNegTwoComplex H hH).d (Int.ofNat q) ω = 0 →
      β ∈ polyFormWeight K (6 * (k : ℤ) - 2) q →
      ω.1.1 = (invH H) ^ k • deRhamAlgMap (toPolyLoc H) β.1 →
      ω ∈ (twistedWtNegTwoComplex H hH).boundaries (Int.ofNat q) by
    exact hind k ω β hω_cyc hβ hω_eq
  intro k
  induction k with
  | zero =>
    intro ω β _ hβ h1
    have hβ0 : β = 0 := by
      rw [polyFormWeight_eq_bot_of_lt (by omega : 6 * ((0 : ℕ) : ℤ) - 2 < q), Submodule.mem_bot] at hβ
      exact hβ
    have hω0 : ω = 0 := by
      apply Subtype.ext; apply Subtype.ext
      rw [h1, hβ0]; simp
    rw [hω0]; exact Submodule.zero_mem _
  | succ m ih =>
    intro ω β hcyc hβ h1
    let c : K := 3 / (3 * ((m + 1 : ℕ) : K) - 1)
    obtain ⟨hdH_β, hdH_dβ⟩ := twistedWtNegTwo_cocycle_dH_beta H hH hH_ne ω β hcyc h1
    -- By homogeneous Koszul exactness at `q + 1 ∈ {1, 2, 3}`, `dβ = dH ∧ μ` with `μ ∈ polyFormWeight (6m - 2) q`!
    obtain ⟨μ, hμ_wt, hμ_eq⟩ := hexpos q hq (6 * ((m + 1 : ℕ) : ℤ) - 2) (deRhamDiff K (Poly4 K) q β)
      (deRhamDiff_mem_polyFormWeight hβ) hdH_dβ
    have hμ_wt' : μ ∈ polyFormWeight K (6 * (m : ℤ) - 2) q := by
      rwa [show (6 * ((m + 1 : ℕ) : ℤ) - 2) - 6 = 6 * (m : ℤ) - 2 by push_cast; ring] at hμ_wt
    -- Now `dH ∧ (β - c • (H • μ)) = 0`!
    let rem : deRhamModule K (Poly4 K) q := β - c • (H • μ)
    have hrem_wt : rem ∈ polyFormWeight K (6 * ((m + 1 : ℕ) : ℤ) - 2) q := by
      refine Submodule.sub_mem _ hβ (Submodule.smul_mem _ c ?_)
      have := homog_smul_mem_polyFormWeight hH hμ_wt'
      rwa [show (6 * (m : ℤ) - 2) + ((6 : ℕ) : ℤ) = 6 * ((m + 1 : ℕ) : ℤ) - 2 by push_cast; ring] at this
    have hdH_rem : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * rem.1 = 0 := by
      change ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * (β.1 - c • (H • μ.1)) = 0
      have hμ_eq' : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * μ.1 =
          deRhamTotalDiff K (Poly4 K) β.1 := hμ_eq
      rw [mul_sub, mul_smul_comm, mul_smul_comm, hμ_eq', hdH_β, sub_self]
    -- Split by `q = 0` vs `q = q' + 1`:
    cases q with
    | zero =>
      have hrem0 : rem = 0 := hex0 rem hdH_rem
      have hβ_eq : β = c • (H • μ) := sub_eq_zero.mp hrem0
      have h1' : ω.1.1 = (invH H) ^ m • deRhamAlgMap (toPolyLoc H) (c • μ).1 := by
        rw [h1, hβ_eq]
        change (invH H) ^ (m + 1) • deRhamAlgMap (toPolyLoc H) (c • (H • μ.1)) =
          (invH H) ^ m • deRhamAlgMap (toPolyLoc H) (c • μ.1)
        rw [map_smul, Algebra.smul_def H, map_mul, deRhamAlgMap_algebraMap,
            ← Algebra.smul_def, smul_comm ((invH H) ^ (m + 1)) c, smul_smul, pow_succ, mul_assoc,
            invH_mul_toPolyLoc_H, mul_one, smul_comm c, map_smul]
      exact ih ω (c • μ) hcyc (Submodule.smul_mem _ c hμ_wt') h1'
    | succ q' =>
      obtain ⟨ν, hν_wt, hν_eq⟩ := hexpos q' (by omega) (6 * ((m + 1 : ℕ) : ℤ) - 2) rem hrem_wt hdH_rem
      have hν_wt' : ν ∈ polyFormWeight K (6 * (m : ℤ) - 2) q' := by
        rwa [show (6 * ((m + 1 : ℕ) : ℤ) - 2) - 6 = 6 * (m : ℤ) - 2 by push_cast; ring] at hν_wt
      cases m with
      | zero =>
        -- At `m = 0`: `6 * 0 - 2 = -2 < q'`, so `μ = 0` and `ν = 0`, hence `β = 0`!
        have hμ0 : μ = 0 := by
          rw [polyFormWeight_eq_bot_of_lt (by omega : 6 * ((0 : ℕ) : ℤ) - 2 < q' + 1), Submodule.mem_bot] at hμ_wt'
          exact hμ_wt'
        have hν0 : ν = 0 := by
          rw [polyFormWeight_eq_bot_of_lt (by omega : 6 * ((0 : ℕ) : ℤ) - 2 < q'), Submodule.mem_bot] at hν_wt'
          exact hν_wt'
        have hβ0 : β.1 = 0 := by
          have : rem.1 = 0 := by rw [← hν_eq, hν0]; simp
          have hsub : β.1 - c • (H • μ.1) = 0 := this
          rw [hμ0] at hsub; simpa using hsub
        have hω0 : ω = 0 := by
          apply Subtype.ext; apply Subtype.ext; rw [h1, hβ0, map_zero, smul_zero]; rfl
        rw [hω0]; exact Submodule.zero_mem _
      | succ m' =>
        -- `m = m' + 1 ≥ 1`: subtract `∇_{1/3}(λ • ν / H^m)` where `λ = 3 / (1 - 3m)`!
        have hlam_den : (1 - 3 * ((m' + 1 : ℕ) : K)) ≠ 0 := by
          have hneg : 1 - 3 * ((m' + 1 : ℕ) : ℤ) < 0 := by omega
          have hne : (1 - 3 * ((m' + 1 : ℕ) : ℤ) : ℤ) ≠ 0 := ne_of_lt hneg
          exact_mod_cast hne
        let lam : K := 3 / (1 - 3 * ((m' + 1 : ℕ) : K))
        have hlam_mul : lam * ((3 : K)⁻¹ - ((m' + 1 : ℕ) : K)) = 1 := by
          dsimp only [lam]; field_simp [hlam_den]
        let η : wtNegTwoSub H hH q' :=
          ⟨⟨(invH H) ^ (m' + 1) • deRhamAlgMap (toPolyLoc H) (lam • ν).1,
            Submodule.smul_mem _ _ (deRhamAlgMap_mem_exteriorPower (toPolyLoc H) (lam • ν).2)⟩,
           ⟨m' + 1, lam • ν, Submodule.smul_mem _ lam hν_wt', rfl⟩⟩
        let dη : wtNegTwoSub H hH (q' + 1) := (twistedWtNegTwoComplex H hH).d (Int.ofNat q') η
        let ω' : wtNegTwoSub H hH (q' + 1) := ω - dη
        have hω'_cyc : (twistedWtNegTwoComplex H hH).d (Int.ofNat (q' + 1)) ω' = 0 := by
          have hd_sub : (twistedWtNegTwoComplex H hH).d (Int.ofNat (q' + 1)) ω' =
              (twistedWtNegTwoComplex H hH).d (Int.ofNat (q' + 1)) ω -
                (twistedWtNegTwoComplex H hH).d (Int.ofNat (q' + 1)) dη :=
            map_sub ((twistedWtNegTwoComplex H hH).d (Int.ofNat (q' + 1)))
              (ω : (twistedWtNegTwoComplex H hH).obj (Int.ofNat (q' + 1)))
              (dη : (twistedWtNegTwoComplex H hH).obj (Int.ofNat (q' + 1)))
          rw [hd_sub, hcyc, show (twistedWtNegTwoComplex H hH).d (Int.ofNat (q' + 1)) dη = 0 from
            (twistedWtNegTwoComplex H hH).d_d (Int.ofNat q') η, sub_self]
        let β' : deRhamModule K (Poly4 K) (q' + 1) := c • μ - lam • deRhamDiff K (Poly4 K) q' ν
        have hβ'_wt : β' ∈ polyFormWeight K (6 * ((m' + 1 : ℕ) : ℤ) - 2) (q' + 1) :=
          Submodule.sub_mem _ (Submodule.smul_mem _ c hμ_wt')
            (Submodule.smul_mem _ lam (deRhamDiff_mem_polyFormWeight hν_wt'))
        have hω'_eq : ω'.1.1 = (invH H) ^ (m' + 1) • deRhamAlgMap (toPolyLoc H) β'.1 :=
          twistedWtNegTwo_step_eq H hH m' q' c lam ω β μ ν h1 hν_eq dη
            (twistedDiff_invH_pow_scaled H m' lam hlam_mul ν.1)
        have hbd' := ih ω' β' hω'_cyc hβ'_wt hω'_eq
        exact mem_boundaries_of_sub_d_mem (C := twistedWtNegTwoComplex H hH) (Int.ofNat q') ω η hbd'

include hH in
/-- **Unconditional Griffiths–Dwork Vanishing Theorem (`H^q(E•) = 0` for EVERY `q ≠ 3`):**
For any smooth degree-6 homogeneous `H ∈ K[x₀, x₁, x₂, x₃]`, the cohomology of the Euler twisted
complex `(Ω•_{S_H/K, wt=-2, ι_E=0}, ∇_{1/3})` vanishes identically in EVERY degree `n ≠ 3`! -/
theorem eulerTwisted_H_subsingleton_of_ne_three (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H))
    {n : ℤ} (hn : n ≠ 3) :
    Subsingleton ((eulerTwistedComplex H hH).H n) := by
  cases n with
  | negSucc _ =>
    refine ⟨fun a b => ?_⟩
    induction a using Submodule.Quotient.induction_on with | H a =>
    induction b using Submodule.Quotient.induction_on with | H b =>
    congr 1; apply Subtype.ext
    rfl
  | ofNat q =>
    by_cases hq : q < 3
    · -- Embed `H^q(E•)` into `H^q(C•) = 0` via `eulerProj ∘ eulerIncl = id`!
      have hC0 := twistedWtNegTwo_H_subsingleton H hH D hpow hq
      have hcomp : (eulerProjChainMap H hH).mapH (Int.ofNat q) ∘
          (eulerInclChainMap H hH).mapH (Int.ofNat q) = id := by
        have := congrArg (fun φ => (φ.mapH (Int.ofNat q) : _ → _)) (eulerProj_comp_eulerIncl H hH)
        simpa [KChainMap.mapH_comp, KChainMap.mapH_id] using this
      have hinj : Function.Injective ((eulerInclChainMap H hH).mapH (Int.ofNat q)) :=
        Function.HasLeftInverse.injective ⟨_, congrFun hcomp⟩
      exact ⟨fun x y => hinj (hC0.elim _ _)⟩
    · -- `q ≥ 4`: `E^q` itself is a subsingleton!
      have hq_ne : q ≠ 3 := fun h => hn (by simp [h])
      have hge : 4 ≤ q := by omega
      have hsub := eulerSub_subsingleton_of_ge_four H hH hge
      refine ⟨fun a b => ?_⟩
      induction a using Submodule.Quotient.induction_on with | H a =>
      induction b using Submodule.Quotient.induction_on with | H b =>
      congr 1; exact Subtype.ext (hsub.elim a.1 b.1)

end VanishingProofs

end FptGriffithsSurj

end

universe u

theorem solution : FptGriffithsSurj.GriffithsVanishProp.{u} where
  eulerTwisted_H_subsingleton_of_ne_three := @FptGriffithsSurj.eulerTwisted_H_subsingleton_of_ne_three.{u}
