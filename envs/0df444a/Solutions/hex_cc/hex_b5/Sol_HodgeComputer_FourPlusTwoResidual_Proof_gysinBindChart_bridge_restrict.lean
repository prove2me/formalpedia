-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_bridge_restrict
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:40:07.507153+00:00
-- url     : https://prove2.me/submissions/7d42beba-6710-404c-82e5-bf9e48fbf875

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

private lemma bridge6Cocycle_restrict_cov20_43 :
    ((refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (7 : ℤ) bridge6Cocycle :
      (cechDeRhamBicomplex sU1xTK cov20).totObj 7) 4 3 ⟨rfl⟩ =
      ((lambda3Cocycle : (cechDeRhamBicomplex sU1xTK cov20).totObj 7) +
        (cechDeRhamBicomplex sU1xTK cov20).totD 6 mu2Cochain) 4 3 ⟨rfl⟩ := by
  funext α
  have h33 : mu2Cochain 3 3 ⟨rfl⟩ α = 0 := mu2Cochain_apply_eq_zero_of_ne ⟨rfl⟩ (by decide) α
  have href := refinementMap_apply sU1xTK cov24 cov20 ρ20 hρ20 7 4 3 ⟨rfl⟩ bridge6Cocycle α
  change (refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (Int.ofNat 7) bridge6Cocycle 4 3 ⟨rfl⟩ α =
    lambda3Cocycle 4 3 ⟨rfl⟩ α +
      (deRhamDiff K (Sec sU1xTK (opensInter cov20.open_ α)) 3 (mu2Cochain 3 3 ⟨rfl⟩ α) +
        (-1 : ℤ) ^ (4 : ℕ) • cechDiff sU1xTK cov20.open_ 4 2 (mu2Cochain 4 2 ⟨rfl⟩) α)
  rw [href, h33, map_zero, zero_add, show (-1 : ℤ) ^ (4 : ℕ) = 1 by decide, one_zsmul]
  let k0 := (e20.symm (α 0)).2
  let W := opensInter cov20.open_ α
  have hk0 : W ≤ rectOpen k0 := (opensInter_le cov20.open_ α 0).trans (open20_le_rectOpen _)
  let res := secRes sU1xTK hk0
  let hW_le' : W ≤ opensInter cov24.open_ (ρ20 ∘ α) :=
    le_iInf fun k => (opensInter_le cov20.open_ α k).trans (hρ20 (α k))
  -- Rewrite LHS `refine` term to `dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0 ...)`:
  have hLHS : deRhamSecRes sU1xTK hW_le' 4
      (bridge6Cocycle 4 3 ⟨rfl⟩ (ρ20 ∘ α)) =
      dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
        (e20.symm (α 0)).1.castSucc (e20.symm (α 1)).1.castSucc
        (e20.symm (α 2)).1.castSucc (e20.symm (α 3)).1.castSucc) := by
    unfold bridge6Cocycle
    rw [dif_pos ⟨rfl, rfl⟩]; dsimp only
    rw [dtMulOmegaTK4_res]
    have he0 : ∀ m : Fin 4, e24.symm (ρ20 (α m)) = ((e20.symm (α m)).1.castSucc, (e20.symm (α m)).2) :=
      fun m => Equiv.symm_apply_apply e24 _
    -- Simplify `bridge6Scalar` under `secRes` via `bridge6_map`:
    let W' := opensInter cov24.open_ (ρ20 ∘ α)
    let k' := (e24.symm ((ρ20 ∘ α) 0)).2
    have hk' : W' ≤ rectOpen k' := (opensInter_le cov24.open_ (ρ20 ∘ α) 0).trans (open24_le_rectOpen _)
    have hres_b : secRes sU1xTK hW_le' (bridge6Scalar k' hk'
        (e24.symm ((ρ20 ∘ α) 0)).1 (e24.symm ((ρ20 ∘ α) 1)).1
        (e24.symm ((ρ20 ∘ α) 2)).1 (e24.symm ((ρ20 ∘ α) 3)).1) =
        bridge6Scalar k' (hW_le'.trans hk')
          (e24.symm ((ρ20 ∘ α) 0)).1 (e24.symm ((ρ20 ∘ α) 1)).1
          (e24.symm ((ρ20 ∘ α) 2)).1 (e24.symm ((ρ20 ∘ α) 3)).1 := by
      dsimp only [bridge6Scalar]
      have huf : ∀ m : Fin 4, IsUnit (cov6Gen (secRes sU1xTK hk' ∘ fRect k')
          (secRes sU1xTK hk' (q5Rect k')) (e24.symm ((ρ20 ∘ α) m)).1) := fun m => by
        have hu := isUnit_cov6Gen_on_inter hk' (opensInter_le cov24.open_ (ρ20 ∘ α) m)
        have hgen : ∀ r : Fin 6, cov6Gen (secRes sU1xTK hk' ∘ fRect k') (secRes sU1xTK hk' (q5Rect k')) r =
            secRes sU1xTK hk' (cov6Gen (fRect k') (q5Rect k') r) := fun r => by fin_cases r <;> rfl
        rwa [hgen]
      rw [map_mul, map_mul, bridge6_map _ _ _ _ (huf 0) (huf 1) (huf 2) (huf 3)]
      have hcomp : ∀ x, secRes sU1xTK hW_le' (secRes sU1xTK hk' x) = secRes sU1xTK (hW_le'.trans hk') x :=
        fun x => AlgHom.congr_fun (secRes_comp sU1xTK hW_le' hk') x
      have hcf : (secRes sU1xTK hW_le' ∘ (secRes sU1xTK hk' ∘ fRect k')) =
          (secRes sU1xTK (hW_le'.trans hk') ∘ fRect k') := funext fun m => hcomp (fRect k' m)
      rw [hcomp, hcomp, hcomp, hcomp, hcf]
    rw [hres_b, dtMulOmegaTK4_chart_change k0 k' hk0 (hW_le'.trans hk'),
      bridge6Scalar_chart_change k0 k' hk0 (hW_le'.trans hk')]
    simp only [Function.comp_apply, he0]
  -- Rewrite `cechDiff mu2Cochain` faces to `dtMulOmegaTK4 k0 hk0 (mu2Scalar k0 hk0 ...)`:
  have hface : ∀ i : Fin 4,
      deRhamSecRes sU1xTK (opensInter_le_face cov20.open_ α i) 4
        (mu2Cochain 4 2 ⟨rfl⟩ (α ∘ i.succAbove)) =
      dtMulOmegaTK4 k0 hk0 (mu2Scalar k0 hk0
        (e20.symm (α (i.succAbove 0))).1 (e20.symm (α (i.succAbove 1))).1
        (e20.symm (α (i.succAbove 2))).1) := by
    intro i
    unfold mu2Cochain
    rw [dif_pos ⟨rfl, rfl⟩]; dsimp only
    rw [dtMulOmegaTK4_res]
    dsimp only [Function.comp_apply]
    let ki := (e20.symm (α (i.succAbove 0))).2
    have hki : W ≤ rectOpen ki :=
      (opensInter_le_face cov20.open_ α i).trans
        ((opensInter_le cov20.open_ (α ∘ i.succAbove) 0).trans (open20_le_rectOpen _))
    rw [dtMulOmegaTK4_chart_change k0 ki hk0 hki]
    congr 1
    let Wi := opensInter cov20.open_ (α ∘ i.succAbove)
    have hWi : Wi ≤ rectOpen ki := (opensInter_le cov20.open_ (α ∘ i.succAbove) 0).trans (open20_le_rectOpen _)
    have hres_m : secRes sU1xTK (opensInter_le_face cov20.open_ α i)
        (mu2Scalar ki hWi (e20.symm (α (i.succAbove 0))).1
          (e20.symm (α (i.succAbove 1))).1 (e20.symm (α (i.succAbove 2))).1) =
        mu2Scalar ki hki (e20.symm (α (i.succAbove 0))).1
          (e20.symm (α (i.succAbove 1))).1 (e20.symm (α (i.succAbove 2))).1 := by
      dsimp only [mu2Scalar]
      have huf : ∀ m : Fin 3, IsUnit ((secRes sU1xTK hWi ∘ fRect ki) (e20.symm (α (i.succAbove m))).1.castSucc) := fun m => by
        have hu := isUnit_cov6Gen_on_inter hWi
          (by rw [open24_castSucc_eq_open20]; exact opensInter_le cov20.open_ (α ∘ i.succAbove) m)
        have hgen : cov6Gen (fRect ki) (q5Rect ki) (e20.symm (α (i.succAbove m))).1.castSucc =
            fRect ki (e20.symm (α (i.succAbove m))).1.castSucc := by
          generalize (e20.symm (α (i.succAbove m))).1 = r; fin_cases r <;> rfl
        change IsUnit (secRes sU1xTK hWi (fRect ki (e20.symm (α (i.succAbove m))).1.castSucc))
        rw [← hgen]; exact hu
      rw [map_mul, mu2_map _ _ _ (huf 0) (huf 1) (huf 2)]
      have hcomp : ∀ x, secRes sU1xTK (opensInter_le_face cov20.open_ α i) (secRes sU1xTK hWi x) =
          secRes sU1xTK hki x := fun x => AlgHom.congr_fun (secRes_comp sU1xTK _ _) x
      have hcf : (secRes sU1xTK (opensInter_le_face cov20.open_ α i) ∘ (secRes sU1xTK hWi ∘ fRect ki)) =
          (secRes sU1xTK hki ∘ fRect ki) := funext fun m => hcomp (fRect ki m)
      have hcft : (secRes sU1xTK (opensInter_le_face cov20.open_ α i) ∘ (secRes sU1xTK hWi ∘ ftRect ki)) =
          (secRes sU1xTK hki ∘ ftRect ki) := funext fun m => hcomp (ftRect ki m)
      rw [hcomp, hcf, hcft]
    rw [hres_m, mu2Scalar_chart_change k0 ki hk0 hki]
  refine hLHS.trans ?_
  unfold lambda3Cocycle
  rw [dif_pos ⟨rfl, rfl⟩]; dsimp only
  change dtMulOmegaTK4 k0 hk0 _ = dtMulOmegaTK4 k0 hk0 _ +
    ∑ i : Fin 4, (-1 : ℤ) ^ i.1 • deRhamSecRes sU1xTK (opensInter_le_face cov20.open_ α i) 4
      (mu2Cochain 4 2 ⟨rfl⟩ (α ∘ i.succAbove))
  simp_rw [hface, ← dtMulOmegaTK4_zsmul]
  rw [← dtMulOmegaTK4_sum, ← dtMulOmegaTK4_add]
  congr 1
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
    pow_zero, pow_one, show ((-1 : ℤ) ^ 2) = 1 by decide, show ((-1 : ℤ) ^ 3) = -1 by decide,
    one_zsmul, neg_one_zsmul]
  have hsucc : ∀ (i : Fin 4) (j : Fin 3),
      i.succAbove j = ![
        ![(1 : Fin 4), 2, 3],
        ![(0 : Fin 4), 2, 3],
        ![(0 : Fin 4), 1, 3],
        ![(0 : Fin 4), 1, 2]] i j := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [hsucc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    bridge6Scalar, lambda3Scalar, mu2Scalar]
  have hu : ∀ m : Fin 4, IsUnit ((res ∘ fRect k0) (e20.symm (α m)).1.castSucc) := fun m => by
    have h1 := isUnit_cov6Gen_on_inter hk0
      (by rw [open24_castSucc_eq_open20]; exact opensInter_le cov20.open_ α m)
    have hgen : cov6Gen (fRect k0) (q5Rect k0) (e20.symm (α m)).1.castSucc =
        fRect k0 (e20.symm (α m)).1.castSucc := by
      generalize (e20.symm (α m)).1 = r; fin_cases r <;> rfl
    change IsUnit (secRes sU1xTK hk0 (fRect k0 (e20.symm (α m)).1.castSucc))
    rw [← hgen]; exact h1
  have hlam := lambda3_add_cech_mu2 (K := K) (res ∘ fRect k0) (res ∘ ftRect k0)
    (res (q5Rect k0)) (res (wuRect k0)) (hu 0) (hu 1) (hu 2) (hu 3)
  dsimp only [res, Function.comp_apply] at hlam
  linear_combination -(secRes sU1xTK hk0 (RRect k0)) * hlam

private lemma bridge6Cocycle_restrict_cov20_52 :
    ((refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (7 : ℤ) bridge6Cocycle :
      (cechDeRhamBicomplex sU1xTK cov20).totObj 7) 5 2 ⟨rfl⟩ =
      ((lambda3Cocycle : (cechDeRhamBicomplex sU1xTK cov20).totObj 7) +
        (cechDeRhamBicomplex sU1xTK cov20).totD 6 mu2Cochain) 5 2 ⟨rfl⟩ := by
  funext α
  have hb : bridge6Cocycle 5 2 ⟨rfl⟩ (ρ20 ∘ α) = 0 := bridge6Cocycle_apply_eq_zero_of_ne ⟨rfl⟩ (by decide) _
  have hl : lambda3Cocycle 5 2 ⟨rfl⟩ α = 0 := lambda3Cocycle_apply_eq_zero_of_ne ⟨rfl⟩ (by decide) α
  have hmc : cechDiff sU1xTK cov20.open_ 5 1 (mu2Cochain 5 1 ⟨rfl⟩) α = 0 :=
    cechDiff_eq_zero_of_apply_eq_zero _ (mu2Cochain_apply_eq_zero_of_ne ⟨rfl⟩ (by decide)) α
  have href := refinementMap_apply sU1xTK cov24 cov20 ρ20 hρ20 7 5 2 ⟨rfl⟩ bridge6Cocycle α
  have hzero : deRhamSecRes sU1xTK (show opensInter cov20.open_ α ≤ opensInter cov24.open_ (ρ20 ∘ α) from
      le_iInf fun k => (opensInter_le cov20.open_ α k).trans (hρ20 (α k))) 5
      (bridge6Cocycle 5 2 ⟨rfl⟩ (ρ20 ∘ α)) = 0 := deRhamSecRes_eq_zero_of_eq_zero _ hb
  change (refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (Int.ofNat 7) bridge6Cocycle 5 2 ⟨rfl⟩ α =
    lambda3Cocycle 5 2 ⟨rfl⟩ α +
      (deRhamDiff K (Sec sU1xTK (opensInter cov20.open_ α)) 4 (mu2Cochain 4 2 ⟨rfl⟩ α) +
        (-1 : ℤ) ^ (5 : ℕ) • cechDiff sU1xTK cov20.open_ 5 1 (mu2Cochain 5 1 ⟨rfl⟩) α)
  refine (href.trans hzero).trans ?_
  rw [hl, hmc, smul_zero, zero_add, add_zero]
  symm
  apply Subtype.ext
  change deRhamTotalDiff K _ _ = 0
  unfold mu2Cochain
  rw [dif_pos ⟨rfl, rfl⟩]; dsimp only
  obtain ⟨g, hloc⟩ := cov20_opensInter_isLocalization α
  exact totDiff_dtMulOmegaTK4_of_isLocalization (e20.symm (α 0)).2 ((opensInter_le cov20.open_ α 0).trans (open20_le_rectOpen _)) g hloc _

theorem bridge6Cocycle_restrict_cov20 :
    (refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (7 : ℤ) bridge6Cocycle =
      (lambda3Cocycle : (cechDeRhamBicomplex sU1xTK cov20).totObj 7) +
        (cechDeRhamBicomplex sU1xTK cov20).totD 6 mu2Cochain := by
  funext p q hpq
  have hpq' : p + q = 7 := hpq.down
  by_cases h43 : p = 4 ∧ q = 3
  · rcases h43 with ⟨rfl, rfl⟩
    exact bridge6Cocycle_restrict_cov20_43
  · by_cases h52 : p = 5 ∧ q = 2
    · rcases h52 with ⟨rfl, rfl⟩
      exact bridge6Cocycle_restrict_cov20_52
    · -- All other bidegrees `(p, q)` with `p + q = 7` vanish on both sides!
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          funext α
          have hb : bridge6Cocycle 0 (q' + 1) hpq (ρ20 ∘ α) = 0 := bridge6Cocycle_apply_eq_zero_of_ne hpq h43 _
          have hl : lambda3Cocycle 0 (q' + 1) hpq α = 0 := lambda3Cocycle_apply_eq_zero_of_ne hpq h43 α
          have hmc : cechDiff sU1xTK cov20.open_ 0 q' (mu2Cochain 0 q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero _ (mu2Cochain_apply_eq_zero_of_ne ⟨by omega⟩ (by omega)) α
          have href := refinementMap_apply sU1xTK cov24 cov20 ρ20 hρ20 7 0 (q' + 1) hpq bridge6Cocycle α
          have hzero : deRhamSecRes sU1xTK (show opensInter cov20.open_ α ≤ opensInter cov24.open_ (ρ20 ∘ α) from
              le_iInf fun k => (opensInter_le cov20.open_ α k).trans (hρ20 (α k))) 0
              (bridge6Cocycle 0 (q' + 1) hpq (ρ20 ∘ α)) = 0 := deRhamSecRes_eq_zero_of_eq_zero _ hb
          change (refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (Int.ofNat 7) bridge6Cocycle 0 (q' + 1) hpq α =
            lambda3Cocycle 0 (q' + 1) hpq α +
              ((0 : deRhamModule K (Sec sU1xTK (opensInter cov20.open_ α)) 0) +
                (-1 : ℤ) ^ (0 : ℕ) • cechDiff sU1xTK cov20.open_ 0 q' (mu2Cochain 0 q' ⟨by omega⟩) α)
          refine (href.trans hzero).trans ?_
          rw [hl, hmc, smul_zero, add_zero, add_zero]
      | succ p' =>
        cases q with
        | zero =>
          funext α
          have hb : bridge6Cocycle (p' + 1) 0 hpq (ρ20 ∘ α) = 0 := bridge6Cocycle_apply_eq_zero_of_ne hpq h43 _
          have hl : lambda3Cocycle (p' + 1) 0 hpq α = 0 := lambda3Cocycle_apply_eq_zero_of_ne hpq h43 α
          have hm : mu2Cochain p' 0 ⟨by omega⟩ α = 0 := mu2Cochain_apply_eq_zero_of_ne ⟨by omega⟩ (by omega) α
          have href := refinementMap_apply sU1xTK cov24 cov20 ρ20 hρ20 7 (p' + 1) 0 hpq bridge6Cocycle α
          have hzero : deRhamSecRes sU1xTK (show opensInter cov20.open_ α ≤ opensInter cov24.open_ (ρ20 ∘ α) from
              le_iInf fun k => (opensInter_le cov20.open_ α k).trans (hρ20 (α k))) (p' + 1)
              (bridge6Cocycle (p' + 1) 0 hpq (ρ20 ∘ α)) = 0 := deRhamSecRes_eq_zero_of_eq_zero _ hb
          change (refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (Int.ofNat 7) bridge6Cocycle (p' + 1) 0 hpq α =
            lambda3Cocycle (p' + 1) 0 hpq α +
              (deRhamDiff K (Sec sU1xTK (opensInter cov20.open_ α)) p' (mu2Cochain p' 0 ⟨by omega⟩ α) + 0)
          refine (href.trans hzero).trans ?_
          rw [hl, hm, map_zero, add_zero, add_zero]
        | succ q' =>
          funext α
          have hb : bridge6Cocycle (p' + 1) (q' + 1) hpq (ρ20 ∘ α) = 0 := bridge6Cocycle_apply_eq_zero_of_ne hpq h43 _
          have hl : lambda3Cocycle (p' + 1) (q' + 1) hpq α = 0 := lambda3Cocycle_apply_eq_zero_of_ne hpq h43 α
          have h1 : ¬ (p' = 4 ∧ q' + 1 = 2) := fun h => h52 ⟨by omega, h.2⟩
          have h2 : ¬ (p' + 1 = 4 ∧ q' = 2) := fun h => h43 ⟨h.1, by omega⟩
          have hm1 : mu2Cochain p' (q' + 1) ⟨by omega⟩ α = 0 := mu2Cochain_apply_eq_zero_of_ne ⟨by omega⟩ h1 α
          have hm2c : cechDiff sU1xTK cov20.open_ (p' + 1) q' (mu2Cochain (p' + 1) q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero _ (mu2Cochain_apply_eq_zero_of_ne ⟨by omega⟩ h2) α
          have href := refinementMap_apply sU1xTK cov24 cov20 ρ20 hρ20 7 (p' + 1) (q' + 1) hpq bridge6Cocycle α
          have hzero : deRhamSecRes sU1xTK (show opensInter cov20.open_ α ≤ opensInter cov24.open_ (ρ20 ∘ α) from
              le_iInf fun k => (opensInter_le cov20.open_ α k).trans (hρ20 (α k))) (p' + 1)
              (bridge6Cocycle (p' + 1) (q' + 1) hpq (ρ20 ∘ α)) = 0 := deRhamSecRes_eq_zero_of_eq_zero _ hb
          change (refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (Int.ofNat 7) bridge6Cocycle (p' + 1) (q' + 1) hpq α =
            lambda3Cocycle (p' + 1) (q' + 1) hpq α +
              (deRhamDiff K (Sec sU1xTK (opensInter cov20.open_ α)) p' (mu2Cochain p' (q' + 1) ⟨by omega⟩ α) +
                (-1 : ℤ) ^ (p' + 1) • cechDiff sU1xTK cov20.open_ (p' + 1) q' (mu2Cochain (p' + 1) q' ⟨by omega⟩) α)
          refine (href.trans hzero).trans ?_
          rw [hl, hm1, hm2c, map_zero, smul_zero, add_zero, add_zero]

/-- Exact evaluation of `bridge6Cocycle` restricted to the Artinian cover `covArt16`:
on any 4-tuple `α : Fin 4 → Fin 16`, it equals `dt ∧ (sgn(j) * ft₁ * f₃ * R / (Q₂ h (3 Q₁²) g₂)) • Ω_{T_K}`! -/
theorem bridge6Cocycle_restrict_covArt16_apply (α : Fin 4 → Fin 16) :
    let k0 := (e16.symm (α 0)).2
    let W := opensInter covArt16.open_ α
    let hk0 : W ≤ rectOpen k0 := (opensInter_le covArt16.open_ α 0).trans (open24_le_rectOpen _)
    ((refinementMap sU1xTK cov24 covArt16 ρArt hρArt).f (Int.ofNat 7) bridge6Cocycle :
      (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α =
      dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
        (artIdx (e16.symm (α 0)).1) (artIdx (e16.symm (α 1)).1)
        (artIdx (e16.symm (α 2)).1) (artIdx (e16.symm (α 3)).1)) := by
  intro k0 W hk0
  have href := refinementMap_apply sU1xTK cov24 covArt16 ρArt hρArt 7 4 3 ⟨rfl⟩ bridge6Cocycle α
  rw [href]
  let W' := opensInter cov24.open_ (ρArt ∘ α)
  let k' := (e24.symm ((ρArt ∘ α) 0)).2
  have hk' : W' ≤ rectOpen k' := (opensInter_le cov24.open_ (ρArt ∘ α) 0).trans (open24_le_rectOpen _)
  have hW_le' : W ≤ W' := le_iInf fun k => (opensInter_le covArt16.open_ α k).trans (hρArt (α k))
  have hb43 : bridge6Cocycle 4 3 ⟨rfl⟩ (ρArt ∘ α) =
      dtMulOmegaTK4 k' hk' (bridge6Scalar k' hk'
        (e24.symm ((ρArt ∘ α) 0)).1 (e24.symm ((ρArt ∘ α) 1)).1
        (e24.symm ((ρArt ∘ α) 2)).1 (e24.symm ((ρArt ∘ α) 3)).1) := by
    unfold bridge6Cocycle
    rw [dif_pos ⟨rfl, rfl⟩]
  change deRhamSecRes sU1xTK hW_le' 4 (bridge6Cocycle 4 3 ⟨rfl⟩ (ρArt ∘ α)) = _
  rw [hb43, dtMulOmegaTK4_res]
  have he0 : ∀ m : Fin 4, e24.symm (ρArt (α m)) = (artIdx (e16.symm (α m)).1, (e16.symm (α m)).2) :=
    fun m => Equiv.symm_apply_apply e24 _
  have hres_b : secRes sU1xTK hW_le' (bridge6Scalar k' hk'
      (e24.symm ((ρArt ∘ α) 0)).1 (e24.symm ((ρArt ∘ α) 1)).1
      (e24.symm ((ρArt ∘ α) 2)).1 (e24.symm ((ρArt ∘ α) 3)).1) =
      bridge6Scalar k' (hW_le'.trans hk')
        (e24.symm ((ρArt ∘ α) 0)).1 (e24.symm ((ρArt ∘ α) 1)).1
        (e24.symm ((ρArt ∘ α) 2)).1 (e24.symm ((ρArt ∘ α) 3)).1 := by
    dsimp only [bridge6Scalar]
    have huf : ∀ m : Fin 4, IsUnit (cov6Gen (secRes sU1xTK hk' ∘ fRect k')
        (secRes sU1xTK hk' (q5Rect k')) (e24.symm ((ρArt ∘ α) m)).1) := fun m => by
      have hu := isUnit_cov6Gen_on_inter hk' (opensInter_le cov24.open_ (ρArt ∘ α) m)
      have hgen : ∀ r : Fin 6, cov6Gen (secRes sU1xTK hk' ∘ fRect k') (secRes sU1xTK hk' (q5Rect k')) r =
          secRes sU1xTK hk' (cov6Gen (fRect k') (q5Rect k') r) := fun r => by fin_cases r <;> rfl
      rwa [hgen]
    rw [map_mul, map_mul, bridge6_map _ _ _ _ (huf 0) (huf 1) (huf 2) (huf 3)]
    have hcomp : ∀ x, secRes sU1xTK hW_le' (secRes sU1xTK hk' x) = secRes sU1xTK (hW_le'.trans hk') x :=
      fun x => AlgHom.congr_fun (secRes_comp sU1xTK hW_le' hk') x
    have hcf : (secRes sU1xTK hW_le' ∘ (secRes sU1xTK hk' ∘ fRect k')) =
        (secRes sU1xTK (hW_le'.trans hk') ∘ fRect k') := funext fun m => hcomp (fRect k' m)
    rw [hcomp, hcomp, hcomp, hcomp, hcf]
  rw [hres_b, dtMulOmegaTK4_chart_change k0 k' hk0 (hW_le'.trans hk'),
    bridge6Scalar_chart_change k0 k' hk0 (hW_le'.trans hk')]
  simp only [Function.comp_apply, he0]

/-- Exact Artinian top-entry evaluation when `(e16.symm (α m)).1 = (0, 1, 2, 3)`:
`bridge6Scalar k0 hk0 0 1 5 4 = ft₁ * f₃ * R / (Q₂ * h * (3 Q₁²) * g₂)`! -/
theorem bridge6Scalar_art_0123 (k0 : Fin 4) {W : U1_x_TK.Opens} (hk0 : W ≤ rectOpen k0)
    (u0 : IsUnit (secRes sU1xTK hk0 (fRect k0 0)))
    (u1 : IsUnit (secRes sU1xTK hk0 (fRect k0 1)))
    (u4 : IsUnit (secRes sU1xTK hk0 (fRect k0 4)))
    (u5 : IsUnit (secRes sU1xTK hk0 (q5Rect k0))) :
    bridge6Scalar k0 hk0 (artIdx 0) (artIdx 1) (artIdx 2) (artIdx 3) =
      secRes sU1xTK hk0 (ftRect k0 1) *
        (secRes sU1xTK hk0 (fRect k0 3) * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 * u5.unit⁻¹.1) *
        secRes sU1xTK hk0 (RRect k0) := by
  dsimp only [bridge6Scalar, artIdx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [bridge6_0154 (secRes sU1xTK hk0 ∘ fRect k0) (secRes sU1xTK hk0 (q5Rect k0))
    (secRes sU1xTK hk0 (wuRect k0)) u0 u1 u4 u5]
  rfl

end FptGysinBindChart

end

theorem solution : FptGysinBindChart.GysinBindChartBridgeRestrictBundle where
  bridge6Cocycle_restrict_cov20 := FptGysinBindChart.bridge6Cocycle_restrict_cov20
  bridge6Cocycle_restrict_covArt16_apply := FptGysinBindChart.bridge6Cocycle_restrict_covArt16_apply
  bridge6Scalar_art_0123 := FptGysinBindChart.bridge6Scalar_art_0123
