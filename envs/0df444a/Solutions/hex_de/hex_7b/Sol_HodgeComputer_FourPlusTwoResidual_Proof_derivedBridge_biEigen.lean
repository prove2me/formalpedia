-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.derivedBridge_biEigen
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:39:26.431009+00:00
-- url     : https://prove2.me/submissions/59cc447d-ecce-41f0-8b43-28258fc660e1

import Definitions.hex_31.hex_65.Def_HodgeComputerFPT_DerivedBridge_Trace
import Definitions.hex_fa.hex_c5.Def_HodgeComputerFPT_GysinBindGlobalAPI

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits HodgeComputer.CechDeRham
open FptSymbols FptNormContactSeed FptNormContactMap FptGysinClass FptPurityGlobal
open FptGysinBindGlobal FptDerivedBridge

noncomputable section

local instance instGradedRingCycGradBiEigen : GradedRing cycGrad :=
  FptCyclicHomotopy.cyclicGradedRing K FptSymbols.genericH genericH_isHomogeneous

private lemma cyclicToTK_preimage_A0_aux : cyclicToTK ⁻¹ᵁ A0_open = A0_cyclic := by
  rw [cyclicToTK, A0_open, A_0, Proj.map_preimage_basicOpen]
  rfl

private def jA0_cyclic_to_A0_aux : A0_cyclic.toScheme ⟶ A0_open.toScheme :=
  T_cyc.homOfLE cyclicToTK_preimage_A0_aux.ge ≫ cyclicToTK ∣_ A0_open

private lemma jA0_cyclic_to_A0_comp_ι_aux :
    jA0_cyclic_to_A0_aux ≫ A0_open.ι = A0_cyclic.ι ≫ cyclicToTK := by
  rw [jA0_cyclic_to_A0_aux, Category.assoc, morphismRestrict_ι, T_cyc.homOfLE_ι_assoc]

private lemma transport_and_cast {L : Type} [Field L] {cz1 cz2 : CharZero L}
    {H : MvPolynomial (Fin 4) L} (hH : H.IsHomogeneous 6)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {c2 : CommRingBox L} (hc : @Field.toCommRing L _ = c2.ring)
    {Y U V : Scheme.{0}} [Y.IsSeparated] [U.IsSeparated] [V.IsSeparated]
    {sY : Y ⟶ Spec (@CommRingCat.of L c2.ring)}
    {sV : V ⟶ Spec (@CommRingCat.of L c2.ring)}
    {iso : @FptCyclicHomotopy.CyclicThreefold L _ cz1 H hH ⟶ Y}
    {inv : Y ⟶ @FptCyclicHomotopy.CyclicThreefold L _ cz1 H hH} (hinv : inv ≫ iso = 𝟙 Y)
    (hiso : iso ≫ sY =
      @FptCyclicHomotopy.sT L _ cz1 H hH ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (hinv_s : inv ≫ @FptCyclicHomotopy.sT L _ cz1 H hH =
      sY ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc.symm))
    {ωY : Y ⟶ Y}
    (hsq_ω : @FptCyclicHomotopy.omegaTK L _ cz1 H hH ζ hζ ≫ iso = iso ≫ ωY)
    (hωY : ωY ≫ sY = sY)
    (hσH : FptCyclicHomotopy.sigmaP3Poly L H = H)
    {σY : Y ⟶ Y}
    (hsq_σ : @FptCyclicHomotopy.sigmaTK L _ cz1 H hH hσH ≫ iso = iso ≫ σY)
    (hσY : σY ≫ sY = sY)
    {iU1 : U ⟶ @FptCyclicHomotopy.CyclicThreefold L _ cz1 H hH}
    {iU2 : U ⟶ @FptCyclicHomotopy.CyclicThreefold L _ cz2 H hH}
    {j1 : U ⟶ (@FptCyclicHomotopy.openTH L _ cz1 H hH).toScheme}
    {j2 : U ⟶ (@FptCyclicHomotopy.openTH L _ cz2 H hH).toScheme}
    {jV : V ⟶ Y} {k : U ⟶ V}
    (hsq_j : (j1 ≫ (@FptCyclicHomotopy.openTH L _ cz1 H hH).ι) ≫ iso = k ≫ jV)
    (hs1 : j1 ≫ @FptCyclicHomotopy.sTH L _ cz1 H hH = iU1 ≫ @FptCyclicHomotopy.sT L _ cz1 H hH)
    (hs2 : j2 ≫ @FptCyclicHomotopy.sTH L _ cz2 H hH = iU2 ≫ @FptCyclicHomotopy.sT L _ cz2 H hH)
    (hjV : jV ≫ sY = sV)
    (hk : k ≫ sV = (iU1 ≫ @FptCyclicHomotopy.sT L _ cz1 H hH) ≫
      eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (hY : Nonempty (FinAffineCover Y))
    (hU : Nonempty (FinAffineCover U)) (hV : Nonempty (FinAffineCover V))
    (w0 : @H_dR L c2.ring Y sY hY 3)
    (hw0_ne : w0 ≠ zeroHC (c := c2.ring))
    (hw0_ω : applyPullbackC (c := c2.ring) hωY hY hY 3 w0 = smulHC (c := c2.ring) ζ w0)
    (hw0_σ : applyPullbackC (c := c2.ring) hσY hY hY 3 w0 = negHC (c := c2.ring) w0)
    (hw0_V : applyPullbackC (c := c2.ring) hjV hV hY 3 w0 = zeroHC (c := c2.ring))
    (hiU : HEq iU1 iU2) (hj : HEq j1 j2) :
    ∃ w : @FptCyclicHomotopy.H_dR_cyclic_zeta L _ cz2 H hH ζ hζ 3,
      w ≠ 0 ∧
      applyPullbackC (c := @Field.toCommRing L _)
        (@FptCyclicHomotopy.sigmaTK_comp_sT L _ cz2 H hH hσH)
        (@FptCyclicHomotopy.tkHasFinAffineCover L _ cz2 H hH)
        (@FptCyclicHomotopy.tkHasFinAffineCover L _ cz2 H hH) 3 w.1 =
        negHC (c := @Field.toCommRing L _) w.1 ∧
      applyPullbackC (c := @Field.toCommRing L _)
        (f := j2 ≫ (@FptCyclicHomotopy.openTH L _ cz2 H hH).ι)
        (sX := iU2 ≫ @FptCyclicHomotopy.sT L _ cz2 H hH)
        (by rw [Category.assoc]; exact hs2)
        hU
        (@FptCyclicHomotopy.tkHasFinAffineCover L _ cz2 H hH) 3 w.1 =
        zeroHC (c := @Field.toCommRing L _) := by
  have hcz : cz1 = cz2 := Subsingleton.elim cz1 cz2
  subst hcz
  have hiU' : iU1 = iU2 := eq_of_heq hiU
  subst hiU'
  have hj' : j1 = j2 := eq_of_heq hj
  subst hj'
  exact @transport_biEigen_res_zero_field L _ cz1 H hH ζ hζ c2 hc Y U V _ _ _
    sY (iU1 ≫ @FptCyclicHomotopy.sT L _ cz1 H hH) sV iso inv hinv hiso hinv_s
    ωY hsq_ω hωY (@FptCyclicHomotopy.sigmaTK L _ cz1 H hH hσH) σY hsq_σ
    (@FptCyclicHomotopy.sigmaTK_comp_sT L _ cz1 H hH hσH) hσY
    (j1 ≫ (@FptCyclicHomotopy.openTH L _ cz1 H hH).ι) jV k hsq_j
    (by rw [Category.assoc]; exact hs1) hjV hk hY hU hV 3 w0 hw0_ne hw0_ω hw0_σ hw0_V

end

theorem solution
    (hne : kunnethProj13 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov gammaGlob_biEigen ≠ 0) :
    ∃ w : FptCyclicHomotopy.H_dR_cyclic_zeta genericH_isHomogeneous zeta3K zeta3K_sq_add_add_one 3,
      w ≠ 0 ∧
      applyPullbackC (c := @Field.toCommRing K _)
        (FptCyclicHomotopy.sigmaTK_comp_sT K FptSymbols.genericH genericH_isHomogeneous
          genericH_sigmaP3)
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous)
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous) 3 w.1 =
        negHC (c := @Field.toCommRing K _) w.1 ∧
      applyPullbackC (c := @Field.toCommRing K _)
        (f := jA0_cyclic_to_openTH ≫ (FptCyclicHomotopy.openTH genericH_isHomogeneous).ι)
        (sX := A0_cyclic.ι ≫ FptCyclicHomotopy.sT K FptSymbols.genericH genericH_isHomogeneous)
        (by rw [Category.assoc]; exact jA0_cyclic_to_openTH_comp_sTH)
        hA0_cyclic_cov
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous) 3 w.1 =
        zeroHC (c := @Field.toCommRing K _) := by
  obtain ⟨w0, hw0_ne, hw0_ω, hw0_σ, hw0_A0⟩ := exists_nonzero_biEigen_res_A0_eq_zero hne
  have hcomp : (jA0_cyclic_to_openTH ≫ (FptCyclicHomotopy.openTH genericH_isHomogeneous).ι) ≫ cyclicToTK =
      jA0_cyclic_to_A0_aux ≫ A0_open.ι := by
    rw [jA0_cyclic_to_openTH_comp_ι, jA0_cyclic_to_A0_comp_ι_aux]
  have hsj : jA0_cyclic_to_A0_aux ≫ (A0_open.ι ≫ sTK) =
      (A0_cyclic.ι ≫ sT_cyc) ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of K c)) hcK) := by
    have h0 : jA0_cyclic_to_A0_aux ≫ (A0_open.ι ≫ sTK) = A0_cyclic.ι ≫ sT_cyc := by
      rw [← Category.assoc, jA0_cyclic_to_A0_comp_ι_aux, Category.assoc, cyclicToTK_comp_sTK]
    simpa using h0
  have hw0_ne' : w0 ≠ zeroHC (c := inferInstance) := by rwa [zeroHC_eq]
  have hw0_ω' : applyPullbackC (c := inferInstance) FptPurityGlobal.omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w0 =
      smulHC (c := inferInstance) zeta3K w0 :=
    (applyPullbackC_eq FptPurityGlobal.omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w0).trans
      (hw0_ω.trans (smulHC_eq zeta3K w0).symm)
  have hw0_σ' : applyPullbackC (c := inferInstance) FptPurityGlobal.sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w0 =
      negHC (c := inferInstance) w0 :=
    (applyPullbackC_eq FptPurityGlobal.sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w0).trans
      (hw0_σ.trans (negHC_eq w0).symm)
  have hw0_A0' : applyPullbackC (c := inferInstance) (f := A0_open.ι) (sY := sTK) rfl hA0_cov ⟨tkCover4⟩ 3 w0 =
      zeroHC (c := inferInstance) :=
    (applyPullbackC_eq (f := A0_open.ι) (sY := sTK) rfl hA0_cov ⟨tkCover4⟩ 3 w0).trans
      (hw0_A0.trans zeroHC_eq.symm)
  refine @transport_and_cast GenericField _ _ _ FptSymbols.genericH genericH_isHomogeneous
    zeta3K zeta3K_sq_add_add_one ⟨inferInstance⟩ hcK
    T_K A0_cyclic.toScheme A0_open.toScheme _ _ _
    sTK (A0_open.ι ≫ sTK) cyclicToTK tkToCyclic
    tkToCyclic_comp_cyclicToTK cyclicToTK_comp_sTK_switch (by simpa using tkToCyclic_comp_sT)
    omegaTK cyclicToTK_comp_omegaTK FptPurityGlobal.omegaTK_comp_sTK
    genericH_sigmaP3 sigmaTK cyclicToTK_comp_sigmaTK FptPurityGlobal.sigmaTK_comp_sTK
    A0_cyclic.ι _ jA0_cyclic_to_openTH _ A0_open.ι jA0_cyclic_to_A0_aux
    hcomp jA0_cyclic_to_openTH_comp_sTH ?_ (rfl : A0_open.ι ≫ sTK = A0_open.ι ≫ sTK) hsj
    ⟨tkCover4⟩ hA0_cyclic_cov hA0_cov w0 hw0_ne' hw0_ω' hw0_σ' hw0_A0' ?_ ?_
  · exact jA0_cyclic_to_openTH_comp_sTH
  · exact HEq.rfl
  · exact HEq.rfl
