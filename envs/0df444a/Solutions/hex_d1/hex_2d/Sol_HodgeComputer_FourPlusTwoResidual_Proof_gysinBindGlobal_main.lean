-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindGlobal_main
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:37:24.840715+00:00
-- url     : https://prove2.me/submissions/a9ede1f2-8384-4a95-b8e8-420575bf413b

import Definitions.hex_00.hex_f4.Def_HodgeComputerFPT_GysinBindGlobal_Class
import Definitions.hex_11.hex_44.Def_HodgeComputerFPT_GysinBindCupAPI
import Theorems.hex_14.hex_89.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindGlobal_poly

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open FptSymbols FptNormContactMap HodgeComputer.CechDeRham FptCech FptPurityBadLocus FptPurityGlobal
open FptGysinClass FptGysinBindChart FptGysinBindP3
open scoped TensorProduct

namespace FptGysinBindGlobal

open FptGysinBindCup

private lemma biEigenProj_eigenvalues {L M : Type} [Field L] [CharZero L]
    [AddCommGroup M] [Module L M]
    (pω pω2 pσ : M →ₗ[L] M) {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hpω2 : pω2 = pω.comp pω) (hpω3 : pω.comp pω2 = LinearMap.id)
    (hpσ2 : pσ.comp pσ = LinearMap.id) (hcomm : pω.comp pσ = pσ.comp pω)
    (x y : M)
    (hy : y = (((2 : L)⁻¹ • (LinearMap.id - pσ)).comp
      ((3 : L)⁻¹ • (LinearMap.id + (ζ ^ 2) • pω + ζ • pω2))) x) :
    pω y = ζ • y ∧ pσ y = (-1 : L) • y :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindGlobal_poly.biEigenProj_eigenvalues
    pω pω2 pσ hζ hpω2 hpω3 hpσ2 hcomm x y hy

private lemma H_dR_pullback_congr_gen {L : Type} [CommRing L] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {f g : X ⟶ Y} (hfg : f = g) (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ) :
    H_dR_pullback hf hX hY n = H_dR_pullback hg hX hY n :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindGlobal_poly.H_dR_pullback_congr_gen
    hfg hf hg hX hY n

private lemma applyPullbackP3_congr_gen {L : Type} [CommRing L] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {f g : X ⟶ Y} (hfg : f = g) (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ)
    (x : H_dR sY hY n) :
    applyPullbackP3 hf hX hY n x = applyPullbackP3 hg hX hY n x :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindGlobal_poly.applyPullbackP3_congr_gen
    hfg hf hg hX hY n x

private lemma H_dR_pullback_comp_congr_gen {L : Type} [CommRing L] {X Y Z : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sZ : Z ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (hfg : f ≫ g = k)
    (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY) (hk : k ≫ sZ = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) :
    (H_dR_pullback hf hX hY n).comp (H_dR_pullback hg hY hZ n) =
      H_dR_pullback hk hX hZ n :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindGlobal_poly.H_dR_pullback_comp_congr_gen
    hfg hf hg hk hX hY hZ n

private lemma H_dR_pullback_comp_apply_gen {L : Type} [CommRing L] {X Y Z : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sZ : Z ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) (x : H_dR sZ hZ n) :
    H_dR_pullback hf hX hY n (H_dR_pullback hg hY hZ n x) =
      H_dR_pullback (show (f ≫ g) ≫ sZ = sX by rw [Category.assoc, hg, hf]) hX hZ n x :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindGlobal_poly.H_dR_pullback_comp_apply_gen
    hf hg hX hY hZ n x

private lemma restrict_left_biEigen_cup_eq {L : Type} [Field L] [CharZero L]
    {X X' Y P P' : Scheme.{0}} [X.IsSeparated] [X'.IsSeparated] [Y.IsSeparated]
    [P.IsSeparated] [P'.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sX' : X' ⟶ Spec (CommRingCat.of L)}
    {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)} {sP' : P' ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (D' : KProdData sX' sY sP')
    (F_U : KProdHom D' D) (hFUY : F_U.fY = 𝟙 Y)
    (Fω Fω2 Fσ : KProdHom D D)
    (hFωX : Fω.fX = 𝟙 X) (hFω2X : Fω2.fX = 𝟙 X) (hFσX : Fσ.fX = 𝟙 X)
    (hX : Nonempty (FinAffineCover X)) (hX' : Nonempty (FinAffineCover X'))
    (hY hY2 : Nonempty (FinAffineCover Y)) (hY_eq : hY = hY2)
    (hP : Nonempty (FinAffineCover P)) (hP' hP'2 : Nonempty (FinAffineCover P'))
    (trFun : H_dR sY hY 6 → L)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : L) (x : H_dR sY hY 6), trFun (c • x) = c * trFun x)
    (htrω : ∀ y : H_dR sY hY 6, trFun (applyPullbackP3 Fω.hY hY hY 6 y) = trFun y)
    (htrω2 : ∀ y : H_dR sY hY 6, trFun (applyPullbackP3 Fω2.hY hY hY 6 y) = trFun y)
    (htrσ : ∀ y : H_dR sY hY 6, trFun (applyPullbackP3 Fσ.hY hY hY 6 y) = trFun y)
    {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (γ β γ_bi : H_dR sP hP 4)
    (hβ : β = (3 : L)⁻¹ • (γ + (ζ ^ 2) • applyPullbackP3 Fω.hP hP hP 4 γ +
      ζ • applyPullbackP3 Fω2.hP hP hP 4 γ))
    (hγ_bi : γ_bi = (2 : L)⁻¹ • (β - applyPullbackP3 Fσ.hP hP hP 4 β))
    (w : H_dR sY hY2 3)
    (hwω : applyPullbackP3 Fω.hY hY2 hY2 3 w = (ζ ^ 2) • w)
    (hwω2 : applyPullbackP3 Fω2.hY hY2 hY2 3 w = ζ • w)
    (hwσ : applyPullbackP3 Fσ.hY hY2 hY2 3 w = -w)
    (γ' : H_dR sP' hP'2 4) (γ'2 : H_dR sP' hP' 4)
    (hγ'_cov : hP'2 = hP') (hγ'_val : hγ'_cov ▸ γ' = γ'2)
    (hγ' : applyPullbackP3 F_U.hP hP'2 hP 4 γ = γ')
    (z' z'' : H_dR sP' hP' 7)
    (hz' : cup43 hP' γ'2 (applyPullbackP3 D'.h₂ hP' hY2 3 w) = z')
    (hz'' : z'' = z') :
    applyPullbackP3 F_U.hX hX' hX 1
        (kunnethPushforward16 D hX hY hP trFun htr_add htr_smul
          (cup43 hP γ_bi (applyPullbackP3 D.h₂ hP hY2 3 w))) =
      kunnethPushforward D' hX' hY hP' 1 6 (mkHdRLinMap hY 6 trFun htr_add htr_smul) z'' :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindGlobal_poly.restrict_left_biEigen_cup_eq
    D D' F_U hFUY Fω Fω2 Fσ hFωX hFω2X hFσX hX hX' hY hY2 hY_eq hP hP' hP'2
    trFun htr_add htr_smul htrω htrω2 htrσ hζ γ β γ_bi hβ hγ_bi w hwω hwω2 hwσ
    γ' γ'2 hγ'_cov hγ'_val hγ' z' z'' hz' hz''

private lemma kunnethProj13_ne_zero_of_restrict_pushforward_ne_zero {L : Type} [Field L]
    {X X' Y P : Scheme.{0}} [X.IsSeparated] [X'.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sX' : X' ⟶ Spec (CommRingCat.of L)}
    {sY : Y ⟶ Spec (CommRingCat.of L)} {sP : P ⟶ Spec (CommRingCat.of L)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hX' : Nonempty (FinAffineCover X'))
    (hY hY2 : Nonempty (FinAffineCover Y)) (hY_eq : hY = hY2) (hP : Nonempty (FinAffineCover P))
    (trFun : H_dR sY hY 6 → L)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : L) (x : H_dR sY hY 6), trFun (c • x) = c * trFun x)
    (z : H_dR sP hP 4) (w : H_dR sY hY2 3) (c : L) (hc : c ≠ 0) (u : H_dR sX' hX' 1) (hu : u ≠ 0)
    (hres : applyPullbackP3 hf hX' hX 1
      (kunnethPushforward16 D hX hY hP trFun htr_add htr_smul
        (cup43 hP z (applyPullbackP3 D.h₂ hP hY2 3 w))) = c • u) :
    kunnethProj13 D hX hY hP z ≠ 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindGlobal_poly.kunnethProj13_ne_zero_of_restrict_pushforward_ne_zero
    hf D hX hX' hY hY2 hY_eq hP trFun htr_add htr_smul z w c hc u hu hres

private lemma exists_nonzero_biEigen_ker_of_kunnethProj13_ne_zero {L : Type} [Field L]
    {X Y P Y₀ P₀ : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    [Y₀.IsSeparated] [P₀.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)}
    {sY₀ : Y₀ ⟶ Spec (CommRingCat.of L)} {sP₀ : P₀ ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (D₀ : KProdData sX sY₀ sP₀)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (hY₀ : Nonempty (FinAffineCover Y₀))
    (hP₀ : Nonempty (FinAffineCover P₀))
    (Hω Hσ : KProdHom D D) (F_res : KProdHom D₀ D)
    (hHωX : Hω.fX = 𝟙 X) (hHσX : Hσ.fX = 𝟙 X) (hFresX : F_res.fX = 𝟙 X)
    (lam : L) (z : H_dR sP hP 4)
    (hzω : applyPullbackP3 Hω.hP hP hP 4 z = lam • z)
    (hzσ : applyPullbackP3 Hσ.hP hP hP 4 z = (-1 : L) • z)
    (hz0 : applyPullbackP3 F_res.hP hP₀ hP 4 z = 0)
    (hne : kunnethProj13 D hX hY hP z ≠ 0) :
    ∃ w : H_dR sY hY 3,
      w ≠ 0 ∧
      applyPullbackP3 Hω.hY hY hY 3 w = lam • w ∧
      applyPullbackP3 Hσ.hY hY hY 3 w = -w ∧
      applyPullbackP3 F_res.hY hY₀ hY 3 w = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindGlobal_poly.exists_nonzero_biEigen_ker_of_kunnethProj13_ne_zero
    D D₀ hX hY hP hY₀ hP₀ Hω Hσ F_res hHωX hHσX hFresX lam z hzω hzσ hz0 hne

private lemma prodIdMap_congr (f g : T_K ⟶ T_K) (hfg : f = g)
    (hf : f ≫ sTK = sTK) (hg : g ≫ sTK = sTK) :
    prodIdMap f hf = prodIdMap g hg := by
  subst hfg; rfl

theorem gammaGlob_biEigen_eigenvalues :
    H_dR_pullback idOmegaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4 gammaGlob_biEigen =
        zeta3K • gammaGlob_biEigen ∧
      H_dR_pullback idSigmaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4 gammaGlob_biEigen =
        (-1 : K) • gammaGlob_biEigen := by
  let pω := H_dR_pullback idOmegaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4
  let pω2 := H_dR_pullback idOmega2CxTKProdHom.hP hCxTK_cov hCxTK_cov 4
  let pσ := H_dR_pullback idSigmaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4
  have hpω2 : pω2 = pω.comp pω :=
    (H_dR_pullback_comp_congr_gen
      (prodIdMap_comp omegaTK omegaTK omegaTK_comp_sTK omegaTK_comp_sTK)
      idOmegaCxTKProdHom.hP idOmegaCxTKProdHom.hP idOmega2CxTKProdHom.hP
      hCxTK_cov hCxTK_cov hCxTK_cov 4).symm
  have hpω3 : pω.comp pω2 = LinearMap.id := by
    have hcomp : idOmegaCxTKProdHom.fP ≫ idOmega2CxTKProdHom.fP = 𝟙 C_x_TK := by
      change prodIdMap omegaTK omegaTK_comp_sTK ≫
        prodIdMap (omegaTK ≫ omegaTK) (by rw [Category.assoc, omegaTK_comp_sTK, omegaTK_comp_sTK]) = 𝟙 C_x_TK
      rw [prodIdMap_comp]
      exact (prodIdMap_congr _ _ omegaTK_pow_three _ (Category.id_comp sTK)).trans prodIdMap_id
    rw [H_dR_pullback_comp_congr_gen hcomp idOmegaCxTKProdHom.hP idOmega2CxTKProdHom.hP
      (Category.id_comp sCxTK) hCxTK_cov hCxTK_cov hCxTK_cov 4, H_dR_pullback_id]
  have hpσ2 : pσ.comp pσ = LinearMap.id := by
    have hcomp : idSigmaCxTKProdHom.fP ≫ idSigmaCxTKProdHom.fP = 𝟙 C_x_TK := by
      change prodIdMap sigmaTK sigmaTK_comp_sTK ≫ prodIdMap sigmaTK sigmaTK_comp_sTK = 𝟙 C_x_TK
      rw [prodIdMap_comp]
      exact (prodIdMap_congr _ _ sigmaTK_sq _ (Category.id_comp sTK)).trans prodIdMap_id
    rw [H_dR_pullback_comp_congr_gen hcomp idSigmaCxTKProdHom.hP idSigmaCxTKProdHom.hP
      (Category.id_comp sCxTK) hCxTK_cov hCxTK_cov hCxTK_cov 4, H_dR_pullback_id]
  have hcomm : pω.comp pσ = pσ.comp pω := by
    have heq : idOmegaCxTKProdHom.fP ≫ idSigmaCxTKProdHom.fP =
        idSigmaCxTKProdHom.fP ≫ idOmegaCxTKProdHom.fP := by
      change prodIdMap omegaTK omegaTK_comp_sTK ≫ prodIdMap sigmaTK sigmaTK_comp_sTK =
        prodIdMap sigmaTK sigmaTK_comp_sTK ≫ prodIdMap omegaTK omegaTK_comp_sTK
      rw [prodIdMap_comp, prodIdMap_comp]
      exact prodIdMap_congr _ _ omegaTK_comm_sigmaTK _ _
    exact (H_dR_pullback_comp_congr_gen heq idOmegaCxTKProdHom.hP idSigmaCxTKProdHom.hP
      (by rw [Category.assoc, idOmegaCxTKProdHom.hP, idSigmaCxTKProdHom.hP])
      hCxTK_cov hCxTK_cov hCxTK_cov 4).trans
      (H_dR_pullback_comp idSigmaCxTKProdHom.hP idOmegaCxTKProdHom.hP hCxTK_cov hCxTK_cov hCxTK_cov 4)
  have hpω_eq : H_dR_pullback (prodIdMap_comp_sCxTK omegaTK omegaTK_comp_sTK) hCxTK_cov hCxTK_cov 4 = pω :=
    H_dR_pullback_congr_gen rfl _ _ hCxTK_cov hCxTK_cov 4
  have hpω2_eq : H_dR_pullback (prodIdMap_comp_sCxTK (omegaTK ≫ omegaTK)
      (by rw [Category.assoc, omegaTK_comp_sTK, omegaTK_comp_sTK])) hCxTK_cov hCxTK_cov 4 = pω2 :=
    H_dR_pullback_congr_gen rfl _ _ hCxTK_cov hCxTK_cov 4
  have hpσ_eq : H_dR_pullback (prodIdMap_comp_sCxTK sigmaTK sigmaTK_comp_sTK) hCxTK_cov hCxTK_cov 4 = pσ :=
    H_dR_pullback_congr_gen rfl _ _ hCxTK_cov hCxTK_cov 4
  have hbi : gammaGlob_biEigen = (((2 : K)⁻¹ • (LinearMap.id - pσ)).comp
      ((3 : K)⁻¹ • (LinearMap.id + (zeta3K ^ 2) • pω + zeta3K • pω2))) gammaGlob := by
    dsimp only [gammaGlob_biEigen, biEigenProj]
    rw [hpσ_eq, hpω_eq, hpω2_eq]
  exact biEigenProj_eigenvalues pω pω2 pσ zeta3K_sq_add_add_one hpω2 hpω3 hpσ2 hcomm
    gammaGlob gammaGlob_biEigen hbi

private lemma bridge6Class_def :
    bridge6Class = H_dR_equiv sU1xTK ⟨cov24⟩ cov24 7
      ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed) := rfl

private lemma H_dR_support_to_H_dR_cov_eq {L : Type} [CommRing L] {X W : Scheme.{0}}
    [X.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sW : W ⟶ Spec (CommRingCat.of L)}
    {j : W ⟶ X} (hj1 hj2 : j ≫ sX = sW)
    (hX1 hX2 : Nonempty (FinAffineCover X)) (hW1 hW2 : Nonempty (FinAffineCover W))
    (n : ℤ) (g1 : H_dR_support hj1 hX1 hW1 n) (g2 : H_dR_support hj2 hX2 hW2 n)
    (hXeq : hX1 = hX2) (hWeq : hW1 = hW2) (hg : hXeq ▸ hWeq ▸ g1 = g2) :
    hXeq ▸ H_dR_support_to_H_dR hj1 hX1 hW1 n g1 =
      H_dR_support_to_H_dR hj2 hX2 hW2 n g2 := by
  cases hXeq; cases hWeq; cases hg; rfl

/-- **Global Fiber Pushforward Restriction Theorem:**
For any Artinian transformation matrix `S` for `gensArtR1` and any `(ω_T, σ_T)`-invariant trace
functional `trFun : H⁶_{dR}(T_K / K) → K` whose pullback to `ℙ³_K` sends `stdEulerClass S.hN e he`
to `δ_{e, diagExpP3 S.N}`, restricting the global fiber pushforward of
`gammaGlob_biEigen ⌣ π₂^*[ω_R]` from `C` to `U₁` yields
`-(1 / 3 : K) • r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N))`. -/
theorem restrict_U1_kunnethPushforward_gammaGlob_biEigen_cup_omegaR (S : ArtSysR1)
    (hf : S.f = gensArtR1) (hd : S.d = degsArt4)
    (trFun : H_dR sTK ⟨tkCover4⟩ 6 → K)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : K) (x : H_dR sTK ⟨tkCover4⟩ 6), trFun (c • x) = c * trFun x)
    (htr_omega : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y)
    (htr_sigma : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (H_dR_pullback sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y)
    (htr_pi : ∀ (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * S.N - 4),
      trFun (H_dR_pullback piTK_comp_sP3 ⟨tkCover4⟩ ⟨p3StdCover⟩ 6 (stdEulerClass S.hN e he)) =
        if e = diagExpP3 S.N then 1 else 0) :
    applyPullbackP3 (f := curveU1.ι) (sY := sC) rfl ⟨curveU1Cover1⟩ ⟨curveCover2⟩ 1
        (kunnethPushforward16 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov
          trFun htr_add htr_smul
          (cup43 hCxTK_cov gammaGlob_biEigen
            (applyPullbackP3 prodDataCxTK.h₂ hCxTK_cov FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK))) =
      (-(1 / 3 : K)) • r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N)) := by
  have htrω : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (applyPullbackP3 idOmegaCxTKProdHom.hY ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y := fun y => by
    rw [applyPullbackP3_congr_gen (f := idOmegaCxTKProdHom.fY) (g := omegaTK) rfl
      idOmegaCxTKProdHom.hY omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y]
    exact htr_omega y
  have htrσ : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (applyPullbackP3 idSigmaCxTKProdHom.hY ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y := fun y => by
    rw [applyPullbackP3_congr_gen (f := idSigmaCxTKProdHom.fY) (g := sigmaTK) rfl
      idSigmaCxTKProdHom.hY sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y]
    exact htr_sigma y
  have htrω2 : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (applyPullbackP3 idOmega2CxTKProdHom.hY ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y := fun y => by
    have hcomp : applyPullbackP3 idOmega2CxTKProdHom.hY ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y =
        H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6
          (H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) := by
      rw [applyPullbackP3_congr_gen (f := idOmega2CxTKProdHom.fY) (g := omegaTK ≫ omegaTK) rfl
        idOmega2CxTKProdHom.hY (by rw [Category.assoc, omegaTK_comp_sTK, omegaTK_comp_sTK])
        ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y]
      exact (H_dR_pullback_comp_apply_gen omegaTK_comp_sTK omegaTK_comp_sTK
        ⟨tkCover4⟩ ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y).symm
    rw [hcomp]
    exact (htr_omega _).trans (htr_omega y)
  have hwω : applyPullbackP3 idOmegaCxTKProdHom.hY FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3
      FptCechOmegaLift.omegaR_TK = (zeta3K ^ 2) • FptCechOmegaLift.omegaR_TK := by
    rw [applyPullbackP3_congr_gen (f := idOmegaCxTKProdHom.fY) (g := omegaTK) rfl
      idOmegaCxTKProdHom.hY omegaTK_comp_sTK FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK]
    exact FptCechOmegaLift.omegaTK_pullback_omegaR_TK
  have hwσ : applyPullbackP3 idSigmaCxTKProdHom.hY FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3
      FptCechOmegaLift.omegaR_TK = -FptCechOmegaLift.omegaR_TK := by
    rw [applyPullbackP3_congr_gen (f := idSigmaCxTKProdHom.fY) (g := sigmaTK) rfl
      idSigmaCxTKProdHom.hY sigmaTK_comp_sTK FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK]
    exact FptCechOmegaLift.sigmaTK_pullback_omegaR_TK
  have hwω2 : applyPullbackP3 idOmega2CxTKProdHom.hY FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3
      FptCechOmegaLift.omegaR_TK = zeta3K • FptCechOmegaLift.omegaR_TK := by
    have hcomp : applyPullbackP3 idOmega2CxTKProdHom.hY FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3
        FptCechOmegaLift.omegaR_TK =
        H_dR_pullback omegaTK_comp_sTK FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3
          (H_dR_pullback omegaTK_comp_sTK FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK) := by
      rw [applyPullbackP3_congr_gen (f := idOmega2CxTKProdHom.fY) (g := omegaTK ≫ omegaTK) rfl
        idOmega2CxTKProdHom.hY (by rw [Category.assoc, omegaTK_comp_sTK, omegaTK_comp_sTK])
        FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK]
      exact (H_dR_pullback_comp_apply_gen omegaTK_comp_sTK omegaTK_comp_sTK
        FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK).symm
    rw [hcomp, FptCechOmegaLift.omegaTK_pullback_omegaR_TK, map_smul,
      FptCechOmegaLift.omegaTK_pullback_omegaR_TK, smul_smul,
      show zeta3K ^ 2 * zeta3K ^ 2 = zeta3K ^ 3 * zeta3K by ring,
      zeta3K_cube, one_mul]
  let β : H_dR sCxTK hCxTK_cov 4 :=
    (3 : K)⁻¹ • (gammaGlob +
      (zeta3K ^ 2) • applyPullbackP3 idOmegaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4 gammaGlob +
      zeta3K • applyPullbackP3 idOmega2CxTKProdHom.hP hCxTK_cov hCxTK_cov 4 gammaGlob)
  have hbi_eq : gammaGlob_biEigen =
      (2 : K)⁻¹ • (β - applyPullbackP3 idSigmaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4 β) := by
    have hβ_def : β = (((3 : K)⁻¹ • (LinearMap.id +
        (zeta3K ^ 2) • H_dR_pullback (prodIdMap_comp_sCxTK omegaTK omegaTK_comp_sTK) hCxTK_cov hCxTK_cov 4 +
        zeta3K • H_dR_pullback (prodIdMap_comp_sCxTK (omegaTK ≫ omegaTK)
          (by rw [Category.assoc, omegaTK_comp_sTK, omegaTK_comp_sTK])) hCxTK_cov hCxTK_cov 4) :
        H_dR sCxTK hCxTK_cov 4 →ₗ[K] H_dR sCxTK hCxTK_cov 4)) gammaGlob := by
      dsimp only [β]
      rw [applyPullbackP3_congr_gen (f := idOmegaCxTKProdHom.fP) (g := prodIdMap omegaTK omegaTK_comp_sTK) rfl
          idOmegaCxTKProdHom.hP (prodIdMap_comp_sCxTK omegaTK omegaTK_comp_sTK) hCxTK_cov hCxTK_cov 4 gammaGlob,
        applyPullbackP3_congr_gen (f := idOmega2CxTKProdHom.fP)
          (g := prodIdMap (omegaTK ≫ omegaTK) (by rw [Category.assoc, omegaTK_comp_sTK, omegaTK_comp_sTK])) rfl
          idOmega2CxTKProdHom.hP (prodIdMap_comp_sCxTK _ _) hCxTK_cov hCxTK_cov 4 gammaGlob]
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, applyPullbackP3]
    rw [applyPullbackP3_congr_gen (f := idSigmaCxTKProdHom.fP) (g := prodIdMap sigmaTK sigmaTK_comp_sTK) rfl
        idSigmaCxTKProdHom.hP (prodIdMap_comp_sCxTK sigmaTK sigmaTK_comp_sTK) hCxTK_cov hCxTK_cov 4 β,
      hβ_def]
    dsimp only [gammaGlob_biEigen, biEigenProj]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      applyPullbackP3]
  have hγ_res : applyPullbackP3 restrictU1ProdHom.hP hU1xTK_cov hCxTK_cov 4 gammaGlob =
      H_dR_support_to_H_dR sWM'_eq hU1xTK_cov hWM'_cov 4 gysinClassM' := by
    rw [applyPullbackP3_congr_gen (f := restrictU1ProdHom.fP) (g := U1_x_TK_open.ι) rfl
      restrictU1ProdHom.hP sU1xTK_eq hU1xTK_cov hCxTK_cov 4 gammaGlob]
    exact globalGysinClass_restrict_U1 hTK_purity
  have hcup_eq : cup43 ⟨cov24⟩
        (H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov24⟩ ⟨covWM'⟩ 4 gysinClassM')
        (applyPullbackP3 prodDataU1xTK.h₂ ⟨cov24⟩ FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK) =
      H_dR_equiv sU1xTK ⟨cov24⟩ cov24 7
        ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed) :=
    gysinClassM'_cup_omegaR_eq_bridge6Cocycle
  have h1 := restrict_left_biEigen_cup_eq (L := K) prodDataCxTK prodDataU1xTK
    restrictU1ProdHom rfl
    idOmegaCxTKProdHom idOmega2CxTKProdHom idSigmaCxTKProdHom rfl rfl rfl
    ⟨curveCover2⟩ ⟨curveU1Cover1⟩ ⟨tkCover4⟩ FptCechOmegaLift.hTK_cov (Subsingleton.elim _ _) hCxTK_cov ⟨cov24⟩ hU1xTK_cov
    trFun htr_add htr_smul htrω htrω2 htrσ zeta3K_sq_add_add_one
    gammaGlob β gammaGlob_biEigen rfl hbi_eq
    FptCechOmegaLift.omegaR_TK hwω hwω2 hwσ
    (H_dR_support_to_H_dR sWM'_eq hU1xTK_cov hWM'_cov 4 gysinClassM')
    (H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov24⟩ ⟨covWM'⟩ 4 gysinClassM')
    (Subsingleton.elim _ _)
    (H_dR_support_to_H_dR_cov_eq sWM'_eq (rfl : WM'_open.ι ≫ sU1xTK = sWM')
      hU1xTK_cov ⟨cov24⟩ hWM'_cov ⟨covWM'⟩ 4 gysinClassM' gysinClassM'
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) rfl)
    hγ_res
    (H_dR_equiv sU1xTK ⟨cov24⟩ cov24 7
      ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed))
    bridge6Class hcup_eq bridge6Class_def
  rw [← applyPullbackP3_congr_gen (f := restrictU1ProdHom.fX) (g := curveU1.ι) rfl
    restrictU1ProdHom.hX rfl ⟨curveU1Cover1⟩ ⟨curveCover2⟩ 1]
  exact h1.trans (kunnethPushforward_bridge6_eq_r1OneForm S hf hd trFun htr_add htr_smul htr_omega htr_pi)

/-- **Nonvanishing of the `(1, 3)` Künneth Component of `gammaGlob_biEigen`:**
Whenever the explicit 1-form class `r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N))`
is nonzero for some Artinian transformation matrix `S` and invariant trace `trFun`, the `(1, 3)`
Künneth component `kunnethProj13` of `gammaGlob_biEigen` in `H¹_{dR}(C / K) ⊗_K H³_{dR}(T_K / K)`
is nonzero. -/
theorem kunnethProj13_gammaGlob_biEigen_ne_zero_of_r1OneForm_ne_zero (S : ArtSysR1)
    (hf : S.f = gensArtR1) (hd : S.d = degsArt4)
    (trFun : H_dR sTK ⟨tkCover4⟩ 6 → K)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : K) (x : H_dR sTK ⟨tkCover4⟩ 6), trFun (c • x) = c * trFun x)
    (htr_omega : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y)
    (htr_sigma : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (H_dR_pullback sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y)
    (htr_pi : ∀ (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * S.N - 4),
      trFun (H_dR_pullback piTK_comp_sP3 ⟨tkCover4⟩ ⟨p3StdCover⟩ 6 (stdEulerClass S.hN e he)) =
        if e = diagExpP3 S.N then 1 else 0)
    (heta : r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N)) ≠ 0) :
    kunnethProj13 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov gammaGlob_biEigen ≠ 0 :=
  kunnethProj13_ne_zero_of_restrict_pushforward_ne_zero (L := K)
    (f := curveU1.ι) (sX := sC) rfl prodDataCxTK
    ⟨curveCover2⟩ ⟨curveU1Cover1⟩ ⟨tkCover4⟩ FptCechOmegaLift.hTK_cov (Subsingleton.elim _ _) hCxTK_cov
    trFun htr_add htr_smul gammaGlob_biEigen FptCechOmegaLift.omegaR_TK
    (-(1 / 3 : K)) (by norm_num)
    (r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N))) heta
    (restrict_U1_kunnethPushforward_gammaGlob_biEigen_cup_omegaR S hf hd
      trFun htr_add htr_smul htr_omega htr_sigma htr_pi)

/-- **Kernel Extraction Theorem:**
From nonvanishing of the `(1, 3)` Künneth component of `gammaGlob_biEigen`, extracts a nonzero
de Rham cohomology class `w ∈ H³_{dR}(T_K / K)` in the joint `(ζ₃, -1)`-eigenspace of
`(ω_T^*, σ_T^*)` whose restriction to the off-graph open `A₀ = D_+(H · F_Z)` vanishes. -/
theorem exists_nonzero_biEigen_res_A0_eq_zero
    (hne : kunnethProj13 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov gammaGlob_biEigen ≠ 0) :
    ∃ w : H_dR sTK ⟨tkCover4⟩ 3,
      w ≠ 0 ∧
      H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w = zeta3K • w ∧
      H_dR_pullback sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w = -w ∧
      H_dR_pullback (f := A0_open.ι) (sY := sTK) rfl hA0_cov ⟨tkCover4⟩ 3 w = 0 := by
  have hω' : applyPullbackP3 idOmegaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4 gammaGlob_biEigen =
      zeta3K • gammaGlob_biEigen := gammaGlob_biEigen_eigenvalues.1
  have hσ' : applyPullbackP3 idSigmaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4 gammaGlob_biEigen =
      (-1 : K) • gammaGlob_biEigen := gammaGlob_biEigen_eigenvalues.2
  have hA0' : applyPullbackP3 restrictA0ProdHom.hP hCxA0_cov hCxTK_cov 4 gammaGlob_biEigen = 0 := by
    rw [applyPullbackP3_congr_gen (f := restrictA0ProdHom.fP)
      (g := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) rfl restrictA0ProdHom.hP rfl hCxA0_cov hCxTK_cov 4]
    exact gammaGlob_biEigen_restrict_A0
  obtain ⟨w, hw_ne, hwω, hwσ, hwA0⟩ := exists_nonzero_biEigen_ker_of_kunnethProj13_ne_zero (L := K)
    prodDataCxTK (prodDataCxTK.restrictRight A0_open)
    ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov hA0_cov hCxA0_cov
    idOmegaCxTKProdHom idSigmaCxTKProdHom restrictA0ProdHom rfl rfl rfl
    zeta3K gammaGlob_biEigen hω' hσ' hA0' hne
  refine ⟨w, hw_ne,
    (applyPullbackP3_congr_gen (f := idOmegaCxTKProdHom.fY) (g := omegaTK) rfl
      idOmegaCxTKProdHom.hY omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w).symm.trans hwω,
    (applyPullbackP3_congr_gen (f := idSigmaCxTKProdHom.fY) (g := sigmaTK) rfl
      idSigmaCxTKProdHom.hY sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w).symm.trans hwσ,
    (applyPullbackP3_congr_gen (f := restrictA0ProdHom.fY) (g := A0_open.ι) rfl
      restrictA0ProdHom.hY rfl hA0_cov ⟨tkCover4⟩ 3 w).symm.trans hwA0⟩

end FptGysinBindGlobal

end

theorem solution :
    FptGysinBindGlobal.GysinBindGlobalMainBundle where
  gammaGlob_biEigen_eigenvalues := FptGysinBindGlobal.gammaGlob_biEigen_eigenvalues
  restrict_U1_kunnethPushforward_gammaGlob_biEigen_cup_omegaR := FptGysinBindGlobal.restrict_U1_kunnethPushforward_gammaGlob_biEigen_cup_omegaR
  kunnethProj13_gammaGlob_biEigen_ne_zero_of_r1OneForm_ne_zero := FptGysinBindGlobal.kunnethProj13_gammaGlob_biEigen_ne_zero_of_r1OneForm_ne_zero
  exists_nonzero_biEigen_res_A0_eq_zero := FptGysinBindGlobal.exists_nonzero_biEigen_res_A0_eq_zero
