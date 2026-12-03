-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_bridge_closed
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:40:00.56105+00:00
-- url     : https://prove2.me/submissions/a598b79f-efc3-47b0-9f42-65b1f90a21a4

import Definitions.hex_eb.hex_b3.Def_HodgeComputerFPT_GysinBindChart_ArtCover
import Theorems.hex_db.hex_f0.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_kaehler

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptGysinBindAlg

namespace FptGysinBindChart

private lemma q5Rect_eq (k : Fin 4) : q5Rect k = fRect k 3 - fRect k 2 * wuRect k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.q5Rect_eq k
private lemma cov24_opensInter_isLocalization {q : ℕ} (α : Fin (q + 1) → Fin 24) :
    let k0 := (e24.symm (α 0)).2
    ∃ g : Sec sU1xTK (rectOpen k0),
      letI : Algebra (Sec sU1xTK (rectOpen k0)) (Sec sU1xTK (opensInter cov24.open_ α)) :=
        (secRes sU1xTK ((opensInter_le cov24.open_ α 0).trans (open24_le_rectOpen _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK (opensInter cov24.open_ α)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.cov24_opensInter_isLocalization α
private lemma isUnit_cov6Gen_on_inter {k0 : Fin 4} {rk : Fin 6 × Fin 4} {W : U1_x_TK.Opens}
    (hk0 : W ≤ rectOpen k0) (hrk : W ≤ open24 rk) :
    IsUnit (secRes sU1xTK hk0 (cov6Gen (fRect k0) (q5Rect k0) rk.1)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.isUnit_cov6Gen_on_inter hk0 hrk
private lemma dtMulOmegaTK4_res (k : Fin 4) {W V : U1_x_TK.Opens} (hW : W ≤ rectOpen k) (hVW : V ≤ W)
    (c : Sec sU1xTK W) :
    deRhamSecRes sU1xTK hVW 4 (dtMulOmegaTK4 k hW c) =
      dtMulOmegaTK4 k (hVW.trans hW) (secRes sU1xTK hVW c) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.dtMulOmegaTK4_res k hW hVW c
private lemma dtMulOmegaTK4_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (c : Sec sU1xTK W) :
    dtMulOmegaTK4 ℓ hℓ c = dtMulOmegaTK4 k hk c :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.dtMulOmegaTK4_chart_change k ℓ hk hℓ c
private lemma dtMulOmegaTK4_zero (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k) :
    dtMulOmegaTK4 k hW 0 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.dtMulOmegaTK4_zero k hW
private lemma dtMulOmegaTK4_add (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k) (c₁ c₂ : Sec sU1xTK W) :
    dtMulOmegaTK4 k hW (c₁ + c₂) = dtMulOmegaTK4 k hW c₁ + dtMulOmegaTK4 k hW c₂ :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.dtMulOmegaTK4_add k hW c₁ c₂
private lemma dtMulOmegaTK4_zsmul (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k) (n : ℤ) (c : Sec sU1xTK W) :
    dtMulOmegaTK4 k hW (n • c) = n • dtMulOmegaTK4 k hW c :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.dtMulOmegaTK4_zsmul k hW n c
private lemma dtMulOmegaTK4_sum {ι : Type*} (s : Finset ι) (k : Fin 4) {W : U1_x_TK.Opens}
    (hW : W ≤ rectOpen k) (c : ι → Sec sU1xTK W) :
    dtMulOmegaTK4 k hW (∑ i ∈ s, c i) = ∑ i ∈ s, dtMulOmegaTK4 k hW (c i) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.dtMulOmegaTK4_sum s k hW c
private lemma bridge6Scalar_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 r3 : Fin 6) :
    bridge6Scalar ℓ hℓ r0 r1 r2 r3 = bridge6Scalar k hk r0 r1 r2 r3 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.bridge6Scalar_chart_change k ℓ hk hℓ r0 r1 r2 r3
private lemma bridge6Cocycle_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 7)) (hne : ¬ (p = 4 ∧ q = 3)) :
    (bridge6Cocycle p q hpq : cechObj sU1xTK cov24.open_ p q) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.bridge6Cocycle_eq_zero_of_ne hpq hne
private lemma bridge6Cocycle_apply_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 7))
    (hne : ¬ (p = 4 ∧ q = 3)) (α : Fin (q + 1) → Fin cov24.m) :
    bridge6Cocycle p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.bridge6Cocycle_apply_eq_zero_of_ne hpq hne α
private lemma lambda3Scalar_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 r3 : Fin 5) :
    lambda3Scalar ℓ hℓ r0 r1 r2 r3 = lambda3Scalar k hk r0 r1 r2 r3 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.lambda3Scalar_chart_change k ℓ hk hℓ r0 r1 r2 r3
private lemma mu2Scalar_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 : Fin 5) :
    mu2Scalar ℓ hℓ r0 r1 r2 = mu2Scalar k hk r0 r1 r2 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.mu2Scalar_chart_change k ℓ hk hℓ r0 r1 r2
private lemma lambda3Cocycle_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 7)) (hne : ¬ (p = 4 ∧ q = 3)) :
    (lambda3Cocycle p q hpq : cechObj sU1xTK cov20.open_ p q) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.lambda3Cocycle_eq_zero_of_ne hpq hne
private lemma lambda3Cocycle_apply_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 7))
    (hne : ¬ (p = 4 ∧ q = 3)) (α : Fin (q + 1) → Fin cov20.m) :
    lambda3Cocycle p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.lambda3Cocycle_apply_eq_zero_of_ne hpq hne α
private lemma mu2Cochain_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 6)) (hne : ¬ (p = 4 ∧ q = 2)) :
    (mu2Cochain p q hpq : cechObj sU1xTK cov20.open_ p q) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.mu2Cochain_eq_zero_of_ne hpq hne
private lemma mu2Cochain_apply_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 6))
    (hne : ¬ (p = 4 ∧ q = 2)) (α : Fin (q + 1) → Fin cov20.m) :
    mu2Cochain p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.mu2Cochain_apply_eq_zero_of_ne hpq hne α
private lemma cov20_opensInter_isLocalization {q : ℕ} (α : Fin (q + 1) → Fin 20) :
    let k0 := (e20.symm (α 0)).2
    ∃ g : Sec sU1xTK (rectOpen k0),
      letI : Algebra (Sec sU1xTK (rectOpen k0)) (Sec sU1xTK (opensInter cov20.open_ α)) :=
        (secRes sU1xTK ((opensInter_le cov20.open_ α 0).trans (open20_le_rectOpen _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK (opensInter cov20.open_ α)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.cov20_opensInter_isLocalization α
private lemma totDiff_dt_mul_smul_omegaTK3_of_isLocalization (k : Fin 4) {W : U1_x_TK.Opens}
    (hW : W ≤ rectOpen k) (g : Sec sU1xTK (rectOpen k))
    (hloc : letI : Algebra (Sec sU1xTK (rectOpen k)) (Sec sU1xTK W) := (secRes sU1xTK hW).toRingHom.toAlgebra;
      IsLocalization.Away g (Sec sU1xTK W))
    (f : Sec sU1xTK W) :
    deRhamTotalDiff K (Sec sU1xTK W)
      (ExteriorAlgebra.ι (Sec sU1xTK W)
          (KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k))) *
        (f • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_kaehler.totDiff_dt_mul_smul_omegaTK3_of_isLocalization
    k hW g hloc f
private lemma totDiff_dtMulOmegaTK4_of_isLocalization (k : Fin 4) {W : U1_x_TK.Opens}
    (hW : W ≤ rectOpen k) (g : Sec sU1xTK (rectOpen k))
    (hloc : letI : Algebra (Sec sU1xTK (rectOpen k)) (Sec sU1xTK W) := (secRes sU1xTK hW).toRingHom.toAlgebra;
      IsLocalization.Away g (Sec sU1xTK W))
    (c : Sec sU1xTK W) :
    deRhamTotalDiff K (Sec sU1xTK W) (dtMulOmegaTK4 k hW c).1 = 0 :=
  totDiff_dt_mul_smul_omegaTK3_of_isLocalization k hW g hloc c

private lemma cechDiff_eq_zero_of_apply_eq_zero {cov : FinAffineCover U1_x_TK} {p q : ℕ}
    (c : cechObj sU1xTK cov.open_ p q) (hc : ∀ β, c β = 0) (α : Fin (q + 2) → Fin cov.m) :
    cechDiff sU1xTK cov.open_ p q c α = 0 := by
  change ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.1 •
      deRhamSecRes sU1xTK (opensInter_le_face cov.open_ α i) p (c (α ∘ i.succAbove)) = 0
  exact Finset.sum_eq_zero fun i _ => by rw [hc, map_zero, smul_zero]

private lemma deRhamSecRes_eq_zero_of_eq_zero {U V : U1_x_TK.Opens} (hVU : V ≤ U) {p : ℕ}
    {x : deRhamSec sU1xTK U p} (hx : x = 0) :
    deRhamSecRes sU1xTK hVU p x = 0 := by
  rw [hx, map_zero]

/-- **`bridge6Cocycle` is a CLOSED total Čech–de Rham 7-cocycle on `cov24`!** -/
theorem bridge6Cocycle_closed :
    (cechDeRhamComplex sU1xTK cov24).d 7 bridge6Cocycle = 0 := by
  change (cechDeRhamBicomplex sU1xTK cov24).totD 7 bridge6Cocycle = 0
  funext p q hpq
  have hpq' : p + q = 8 := hpq.down
  -- Only `(p=5, q=3)` (vertical `d_dR` of `(4,3)`) and `(p=4, q=4)` (horizontal `δ` of `(4,3)`) can be nonzero!
  by_cases h53 : p = 5 ∧ q = 3
  · rcases h53 with ⟨rfl, rfl⟩
    funext α
    have h52c : cechDiff sU1xTK cov24.open_ 5 2 (bridge6Cocycle 5 2 ⟨rfl⟩) α = 0 :=
      cechDiff_eq_zero_of_apply_eq_zero _ (bridge6Cocycle_apply_eq_zero_of_ne ⟨rfl⟩ (by decide)) α
    change deRhamDiff K (Sec sU1xTK (opensInter cov24.open_ α)) 4 (bridge6Cocycle 4 3 ⟨rfl⟩ α) +
        (-1 : ℤ) ^ (5 : ℕ) • cechDiff sU1xTK cov24.open_ 5 2 (bridge6Cocycle 5 2 ⟨rfl⟩) α = 0
    rw [h52c, smul_zero, add_zero]
    -- Vertical `d_dR` vanishes identically by `totDiff_dt_mul_smul_omegaTK3_of_isLocalization`!
    apply Subtype.ext
    change deRhamTotalDiff K _ _ = 0
    unfold bridge6Cocycle
    rw [dif_pos ⟨rfl, rfl⟩]; dsimp only
    obtain ⟨g, hloc⟩ := cov24_opensInter_isLocalization α
    exact totDiff_dtMulOmegaTK4_of_isLocalization (e24.symm (α 0)).2 ((opensInter_le cov24.open_ α 0).trans (open24_le_rectOpen _)) g hloc _
  · by_cases h44 : p = 4 ∧ q = 4
    · rcases h44 with ⟨rfl, rfl⟩
      funext α
      have h34 : bridge6Cocycle 3 4 ⟨rfl⟩ α = 0 :=
        bridge6Cocycle_apply_eq_zero_of_ne ⟨rfl⟩ (by decide) α
      change deRhamDiff K (Sec sU1xTK (opensInter cov24.open_ α)) 3 (bridge6Cocycle 3 4 ⟨rfl⟩ α) +
          (-1 : ℤ) ^ (4 : ℕ) • cechDiff sU1xTK cov24.open_ 4 3 (bridge6Cocycle 4 3 ⟨rfl⟩) α = 0
      rw [h34, map_zero, zero_add]
      have hsign : (-1 : ℤ) ^ (4 : ℕ) = 1 := by decide
      rw [hsign, one_zsmul]
      -- Horizontal Čech differential `δ(bridge6Cocycle)` vanishes identically by `FptGysinBindAlg.bridge6_cech`!
      let k0 := (e24.symm (α 0)).2
      let W := opensInter cov24.open_ α
      have hk0 : W ≤ rectOpen k0 := (opensInter_le cov24.open_ α 0).trans (open24_le_rectOpen _)
      let res := secRes sU1xTK hk0
      have hface : ∀ i : Fin 5,
          deRhamSecRes sU1xTK (opensInter_le_face cov24.open_ α i) 4
            (bridge6Cocycle 4 3 ⟨rfl⟩ (α ∘ i.succAbove)) =
          dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
            (e24.symm (α (i.succAbove 0))).1 (e24.symm (α (i.succAbove 1))).1
            (e24.symm (α (i.succAbove 2))).1 (e24.symm (α (i.succAbove 3))).1) := by
        intro i
        unfold bridge6Cocycle
        rw [dif_pos ⟨rfl, rfl⟩]; dsimp only
        rw [dtMulOmegaTK4_res]
        dsimp only [Function.comp_apply]
        let ki := (e24.symm (α (i.succAbove 0))).2
        have hki : W ≤ rectOpen ki :=
          (opensInter_le_face cov24.open_ α i).trans
            ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _))
        rw [dtMulOmegaTK4_chart_change k0 ki hk0 hki]
        congr 1
        -- Pull `bridge6Scalar` along `secRes` (using `bridge6_map`) and change chart `ki → k0`:
        have hres_s : secRes sU1xTK (opensInter_le_face cov24.open_ α i)
            (bridge6Scalar ki ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _))
              (e24.symm (α (i.succAbove 0))).1 (e24.symm (α (i.succAbove 1))).1
              (e24.symm (α (i.succAbove 2))).1 (e24.symm (α (i.succAbove 3))).1) =
            bridge6Scalar ki hki
              (e24.symm (α (i.succAbove 0))).1 (e24.symm (α (i.succAbove 1))).1
              (e24.symm (α (i.succAbove 2))).1 (e24.symm (α (i.succAbove 3))).1 := by
          dsimp only [bridge6Scalar]
          have huf : ∀ m : Fin 4, IsUnit (cov6Gen
              (secRes sU1xTK ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _)) ∘ fRect ki)
              (secRes sU1xTK ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _)) (q5Rect ki))
              (e24.symm (α (i.succAbove m))).1) := fun m => by
            have hu := isUnit_cov6Gen_on_inter
              ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _))
              (opensInter_le cov24.open_ (α ∘ i.succAbove) m)
            have hgen : ∀ r : Fin 6,
                cov6Gen (secRes sU1xTK ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _)) ∘ fRect ki)
                  (secRes sU1xTK ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _)) (q5Rect ki)) r =
                secRes sU1xTK ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _))
                  (cov6Gen (fRect ki) (q5Rect ki) r) := fun r => by fin_cases r <;> rfl
            rwa [hgen]
          rw [map_mul, map_mul, bridge6_map _ _ _ _ (huf 0) (huf 1) (huf 2) (huf 3)]
          have hcomp : ∀ x, secRes sU1xTK (opensInter_le_face cov24.open_ α i)
              (secRes sU1xTK ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _)) x) =
              secRes sU1xTK hki x := fun x =>
            AlgHom.congr_fun (secRes_comp sU1xTK _ _) x
          have hcf : (secRes sU1xTK (opensInter_le_face cov24.open_ α i) ∘
              (secRes sU1xTK ((opensInter_le cov24.open_ (α ∘ i.succAbove) 0).trans (open24_le_rectOpen _)) ∘ fRect ki)) =
              (secRes sU1xTK hki ∘ fRect ki) := funext fun m => hcomp (fRect ki m)
          rw [hcomp, hcomp, hcomp, hcomp, hcf]
        rw [hres_s, bridge6Scalar_chart_change k0 ki hk0 hki]
      change ∑ i : Fin 5, (-1 : ℤ) ^ i.1 •
          deRhamSecRes sU1xTK (opensInter_le_face cov24.open_ α i) 4
            (bridge6Cocycle 4 3 ⟨rfl⟩ (α ∘ i.succAbove)) = 0
      simp_rw [hface, ← dtMulOmegaTK4_zsmul]
      rw [← dtMulOmegaTK4_sum, ← dtMulOmegaTK4_zero k0 hk0]
      congr 1
      rw [Fin.sum_univ_five]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).1 = 3 by rfl,
        show (4 : Fin 5).1 = 4 by rfl, pow_zero, pow_one,
        show ((-1 : ℤ) ^ 2) = 1 by decide, show ((-1 : ℤ) ^ 3) = -1 by decide,
        show ((-1 : ℤ) ^ 4) = 1 by decide, one_zsmul, neg_one_zsmul]
      have hsucc : ∀ (i : Fin 5) (j : Fin 4),
          i.succAbove j = ![
            ![(1 : Fin 5), 2, 3, 4],
            ![(0 : Fin 5), 2, 3, 4],
            ![(0 : Fin 5), 1, 3, 4],
            ![(0 : Fin 5), 1, 2, 4],
            ![(0 : Fin 5), 1, 2, 3]] i j := by
        intro i j; fin_cases i <;> fin_cases j <;> rfl
      simp only [hsucc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, bridge6Scalar]
      have hrel : (res ∘ fRect k0) 2 * (res ∘ fRect k0) 3 +
          (res ∘ fRect k0) 0 * (res ∘ fRect k0) 4 +
          (res ∘ fRect k0) 1 * (res ∘ fRect k0) 5 = 0 := by
        simp only [Function.comp_apply, ← map_mul, ← map_add, fRect_rel k0, map_zero]
      have hq5 : res (q5Rect k0) = (res ∘ fRect k0) 3 - (res ∘ fRect k0) 2 * res (wuRect k0) := by
        simp only [Function.comp_apply, ← map_mul, ← map_sub, q5Rect_eq k0]
      have hu : ∀ m : Fin 5, IsUnit (cov6Gen (res ∘ fRect k0) (res (q5Rect k0)) (e24.symm (α m)).1) := by
        intro m
        have h1 := isUnit_cov6Gen_on_inter hk0 (opensInter_le cov24.open_ α m)
        have hgen : ∀ r : Fin 6, cov6Gen (res ∘ fRect k0) (res (q5Rect k0)) r =
            res (cov6Gen (fRect k0) (q5Rect k0) r) := fun r => by fin_cases r <;> rfl
        rwa [hgen]
      have hcech := bridge6_cech hrel hq5 (hu 0) (hu 1) (hu 2) (hu 3) (hu 4)
      linear_combination (res (ftRect k0 1) * res (RRect k0)) * hcech
    · -- All other bidegrees `(p, q)` with `p + q = 8` have both `(p-1, q)` and `(p, q-1)` equal to `0`!
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          funext α
          have h0c : cechDiff sU1xTK cov24.open_ 0 q' (bridge6Cocycle 0 q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero _ (bridge6Cocycle_apply_eq_zero_of_ne ⟨by omega⟩ (by omega)) α
          change (0 : deRhamModule K (Sec sU1xTK (opensInter cov24.open_ α)) 0) +
            (-1 : ℤ) ^ (0 : ℕ) • cechDiff sU1xTK cov24.open_ 0 q' (bridge6Cocycle 0 q' ⟨by omega⟩) α = 0
          rw [h0c, smul_zero, add_zero]
      | succ p' =>
        cases q with
        | zero =>
          funext α
          have h0 : bridge6Cocycle p' 0 ⟨by omega⟩ α = 0 :=
            bridge6Cocycle_apply_eq_zero_of_ne ⟨by omega⟩ (by omega) α
          change deRhamDiff K (Sec sU1xTK (opensInter cov24.open_ α)) p' (bridge6Cocycle p' 0 ⟨by omega⟩ α) + 0 = 0
          rw [h0, map_zero, add_zero]
        | succ q' =>
          funext α
          have h1 : ¬ (p' = 4 ∧ q' + 1 = 3) := fun h => h53 ⟨by omega, h.2⟩
          have h2 : ¬ (p' + 1 = 4 ∧ q' = 3) := fun h => h44 ⟨h.1, by omega⟩
          have hb1 : bridge6Cocycle p' (q' + 1) ⟨by omega⟩ α = 0 :=
            bridge6Cocycle_apply_eq_zero_of_ne ⟨by omega⟩ h1 α
          have hb2c : cechDiff sU1xTK cov24.open_ (p' + 1) q' (bridge6Cocycle (p' + 1) q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero _ (bridge6Cocycle_apply_eq_zero_of_ne ⟨by omega⟩ h2) α
          change deRhamDiff K (Sec sU1xTK (opensInter cov24.open_ α)) p' (bridge6Cocycle p' (q' + 1) ⟨by omega⟩ α) +
            (-1 : ℤ) ^ (p' + 1) • cechDiff sU1xTK cov24.open_ (p' + 1) q' (bridge6Cocycle (p' + 1) q' ⟨by omega⟩) α = 0
          rw [hb1, hb2c, map_zero, smul_zero, add_zero]

end FptGysinBindChart

end

theorem solution : FptGysinBindChart.GysinBindChartBridgeClosedBundle where
  bridge6Cocycle_closed := FptGysinBindChart.bridge6Cocycle_closed
