-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.etale_compactSupport_lowDegree_leray_projectiveLineTower
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T04:34:21.031463+00:00
-- url     : https://prove2.me/submissions/9451b553-4a20-4f04-a804-eecd6404b295

import Mathlib
import Definitions.hex_c4.hex_fc.Def_RPLib_FX_EtOrth_002
import Definitions.hex_a1.hex_dc.Def_RPLib_FX_EtPBCC2_004

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory Limits

theorem solution_aux
    (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (hΛfin : Finite Λ)
    (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (S : Scheme.{0}) [IsNoetherian S] (gS : S ⟶ Spec (.of K)) [LocallyOfFiniteType gS]
    (π : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶ Spec (.of K))
    (hπ : π = Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))))
    (T : ℕ → Σ Y : Scheme.{0}, Y ⟶ S)
    (hT0 : T 0 = ⟨pullback π gS, pullback.snd π gS⟩)
    (hTs : ∀ k, T (k + 1) =
      ⟨pullback π ((T k).2 ≫ gS), pullback.snd π ((T k).2 ≫ gS) ≫ (T k).2⟩)
    (n : ℕ) {X₀ Z₀ : Scheme.{0}} (j₀ : X₀ ⟶ Z₀) [IsOpenImmersion j₀]
    (i₀ : Z₀ ⟶ (T n).1) [IsClosedImmersion i₀] (f₀ : X₀ ⟶ S) (hf₀ : f₀ = j₀ ≫ i₀ ≫ (T n).2)
    {Y Z P : Scheme.{0}} (j : Y ⟶ Z) [IsOpenImmersion j] (i : Z ⟶ P) [IsClosedImmersion i]
    (p : P ⟶ S) [IsProper p] (g : Y ⟶ S) (hg : g = j ≫ i ≫ p)
    (jB : pullback f₀ g ⟶ pullback (i₀ ≫ (T n).2) g) [IsOpenImmersion jB]
    (hjB : jB ≫ pullback.fst (i₀ ≫ (T n).2) g = pullback.fst f₀ g ≫ j₀ ∧
      jB ≫ pullback.snd (i₀ ≫ (T n).2) g = pullback.snd f₀ g)
    (iB : pullback (i₀ ≫ (T n).2) g ⟶ pullback (T n).2 g) [IsClosedImmersion iB]
    (hiB : iB ≫ pullback.fst (T n).2 g = pullback.fst (i₀ ≫ (T n).2) g ≫ i₀ ∧
      iB ≫ pullback.snd (T n).2 g = pullback.snd (i₀ ≫ (T n).2) g)
    (jP : pullback f₀ g ⟶ pullback (i₀ ≫ (T n).2) (i ≫ p)) [IsOpenImmersion jP]
    (hjP : jP ≫ pullback.fst (i₀ ≫ (T n).2) (i ≫ p) = pullback.fst f₀ g ≫ j₀ ∧
      jP ≫ pullback.snd (i₀ ≫ (T n).2) (i ≫ p) = pullback.snd f₀ g ≫ j)
    (iP : pullback (i₀ ≫ (T n).2) (i ≫ p) ⟶ pullback (T n).2 p) [IsClosedImmersion iP]
    (hiP : iP ≫ pullback.fst (T n).2 p = pullback.fst (i₀ ≫ (T n).2) (i ≫ p) ≫ i₀ ∧
      iP ≫ pullback.snd (T n).2 p = pullback.snd (i₀ ≫ (T n).2) (i ≫ p) ≫ i)
    (EB : Y.Etale ⥤ (pullback (T n).2 g).Etale)
    (hEB : EB = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) (pullback.snd (T n).2 g))
    [EB.IsContinuous Y.smallEtaleTopology (pullback (T n).2 g).smallEtaleTopology]
    [(EB.sheafPushforwardContinuous (ModuleCat.{0} Λ) Y.smallEtaleTopology
      (pullback (T n).2 g).smallEtaleTopology).Additive]
    (EiB : (pullback (T n).2 g).Etale ⥤ (pullback (i₀ ≫ (T n).2) g).Etale)
    (hEiB : EiB = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) iB)
    [EiB.IsContinuous (pullback (T n).2 g).smallEtaleTopology
      (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology]
    (EjB : (pullback f₀ g).Etale ⥤ (pullback (i₀ ≫ (T n).2) g).Etale)
    (hEjB : EjB = MorphismProperty.Over.map (P := @Etale) ⊤ (inferInstance : Etale jB))
    [EjB.IsContinuous (pullback f₀ g).smallEtaleTopology (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology]
    [(EjB.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
      (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology).IsRightAdjoint]
    (Ei : P.Etale ⥤ Z.Etale) (hEi : Ei = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) i)
    [Ei.IsContinuous P.smallEtaleTopology Z.smallEtaleTopology]
    (Ej : Y.Etale ⥤ Z.Etale) (hEj : Ej = MorphismProperty.Over.map (P := @Etale) ⊤ (inferInstance : Etale j))
    [Ej.IsContinuous Y.smallEtaleTopology Z.smallEtaleTopology]
    [(Ej.sheafPushforwardContinuous (ModuleCat.{0} Λ) Y.smallEtaleTopology Z.smallEtaleTopology).IsRightAdjoint]
    (EiP : (pullback (T n).2 p).Etale ⥤ (pullback (i₀ ≫ (T n).2) (i ≫ p)).Etale)
    (hEiP : EiP = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) iP)
    [EiP.IsContinuous (pullback (T n).2 p).smallEtaleTopology
      (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology]
    (EjP : (pullback f₀ g).Etale ⥤ (pullback (i₀ ≫ (T n).2) (i ≫ p)).Etale)
    (hEjP : EjP = MorphismProperty.Over.map (P := @Etale) ⊤ (inferInstance : Etale jP))
    [EjP.IsContinuous (pullback f₀ g).smallEtaleTopology
      (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology]
    [(EjP.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
      (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology).IsRightAdjoint]
    (F : Sheaf (pullback f₀ g).smallEtaleTopology (ModuleCat.{0} Λ))
    (hF : IsZero
      (((EB.sheafPushforwardContinuous (ModuleCat.{0} Λ) Y.smallEtaleTopology
              (pullback (T n).2 g).smallEtaleTopology).rightDerived 0).obj
              ((EiB.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback (T n).2 g).smallEtaleTopology
                (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology).obj
                ((EjB.sheafPullback (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
                  (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology).obj F)))) :
    Subsingleton (Abelian.Ext ((constantSheaf (pullback (T n).2 p).smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ))
        ((EiP.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback (T n).2 p).smallEtaleTopology
          (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology).obj
          ((EjP.sheafPullback (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
            (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology).obj F)) 0 : Type) ∧
    Nonempty
      ((Abelian.Ext ((constantSheaf P.smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ))
        ((Ei.sheafPushforwardContinuous (ModuleCat.{0} Λ) P.smallEtaleTopology Z.smallEtaleTopology).obj
          ((Ej.sheafPullback (ModuleCat.{0} Λ) Y.smallEtaleTopology Z.smallEtaleTopology).obj
            (((EB.sheafPushforwardContinuous (ModuleCat.{0} Λ) Y.smallEtaleTopology
              (pullback (T n).2 g).smallEtaleTopology).rightDerived 1).obj
              ((EiB.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback (T n).2 g).smallEtaleTopology
                (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology).obj
                ((EjB.sheafPullback (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
                  (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology).obj F))))) 0 : Type) ≃+
      (Abelian.Ext ((constantSheaf (pullback (T n).2 p).smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ))
        ((EiP.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback (T n).2 p).smallEtaleTopology
          (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology).obj
          ((EjP.sheafPullback (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
            (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology).obj F)) 1 : Type)) := by
  obtain ⟨e, he⟩ := ExpChar.exists K
  have := hΛfin
  have : Fact l.Prime := ⟨hl⟩
  subst hπ
  have hT : T = fun k => RamanujanPetersson.EtPBC.towerP K gS k := by
    funext k
    induction k with
    | zero => exact hT0
    | succ k ih => rw [hTs k, ih]; rfl
  subst hT hf₀ hg
  have ejB : jB = pullback.map _ _ _ _ j₀ (𝟙 Y) (𝟙 S) (by simp) (by simp) :=
    pullback.hom_ext (by rw [hjB.1]; exact (pullback.lift_fst _ _ _).symm)
      (by rw [hjB.2]; exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm)
  have eiB : iB = pullback.map _ _ _ _ i₀ (𝟙 Y) (𝟙 S) (by simp) (by simp) :=
    pullback.hom_ext (by rw [hiB.1]; exact (pullback.lift_fst _ _ _).symm)
      (by rw [hiB.2]; exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm)
  have ejP : jP = pullback.map _ _ _ _ j₀ j (𝟙 S) (by simp) (by simp) :=
    pullback.hom_ext (by rw [hjP.1]; exact (pullback.lift_fst _ _ _).symm)
      (by rw [hjP.2]; exact (pullback.lift_snd _ _ _).symm)
  have eiP : iP = pullback.map _ _ _ _ i₀ i (𝟙 S) (by simp) (by simp) :=
    pullback.hom_ext (by rw [hiP.1]; exact (pullback.lift_fst _ _ _).symm)
      (by rw [hiP.2]; exact (pullback.lift_snd _ _ _).symm)
  subst ejB eiB ejP eiP
  subst hEB hEiB hEjB hEi hEj hEiP hEjP
  have hΛ' : ∀ x : Λ, (l ^ m) • x = 0 := fun x => by
    rw [nsmul_eq_mul, hΛ, zero_mul]
  have key : ∀ k, RamanujanPetersson.EtPBC.C2.IsTower K gS (RamanujanPetersson.EtPBC.towerP K gS k).2 := by
    intro k
    induction k with
    | zero => exact RamanujanPetersson.EtPBC.C2.IsTower.base
    | succ k ih => exact RamanujanPetersson.EtPBC.C2.IsTower.step (RamanujanPetersson.EtPBC.towerP K gS k).2 ih
  let c0 : RamanujanPetersson.EtCompact.Cpt (j₀ ≫ i₀ ≫ (RamanujanPetersson.EtPBC.towerP K gS n).2) :=
    { P := (RamanujanPetersson.EtPBC.towerP K gS n).1, Z := Z₀, j := j₀, i := i₀,
      fbar := (RamanujanPetersson.EtPBC.towerP K gS n).2,
      isOpenImmersion_j := inferInstance, isClosedImmersion_i := inferInstance,
      isProper_fbar := inferInstance, comm := rfl }
  let d : RamanujanPetersson.EtCompact.Cpt (j ≫ i ≫ p) :=
    { P := P, Z := Z, j := j, i := i, fbar := p,
      isOpenImmersion_j := inferInstance, isClosedImmersion_i := inferInstance,
      isProper_fbar := inferInstance, comm := rfl }
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ p)
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (i ≫ p)
  have : IsNoetherian Z := { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }
  have hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j →
      RamanujanPetersson.EtPBC.PBCGood Λ (RamanujanPetersson.EtLeray.prZ c0 d)
        (RamanujanPetersson.EtSheaves.geomPtAt x) := fun x hx _ => by
    have := RamanujanPetersson.EtPBC.isIso_geomPtAt ((i ≫ p) ≫ gS) x hx
    exact RamanujanPetersson.EtPBC.C2.IsTower.good K Λ e l hlK m hΛ' ((i ≫ p) ≫ gS)
      (RamanujanPetersson.EtSheaves.geomPtAt x) ((key n).baseChange (i ≫ p))
  have := RamanujanPetersson.EtOrth.hc0_subsingleton c0 d ((i ≫ p) ≫ gS) hP F hF
  exact ⟨(RamanujanPetersson.EtLeray.hcUnivExtEquiv (c0.prod d) F 0).symm.injective.subsingleton,
    ⟨(RamanujanPetersson.EtLeray.hcUnivExtEquiv d _ 0).symm.trans
      ((RamanujanPetersson.EtOrth.hcLow1Equiv c0 d ((i ≫ p) ≫ gS) hP F hF).trans
        (RamanujanPetersson.EtLeray.hcUnivExtEquiv (c0.prod d) F 1))⟩⟩

-- The Definitions chain declares global instances (EtMV.etsh_enoughInjectives, GalTrE.hasExtEt); erase them so
-- the statement below elaborates exactly as the Mathlib-only formal statement does (Mathlib's own instances).
attribute [-instance] RamanujanPetersson.EtPBC.EtMV.etsh_enoughInjectives
attribute [-instance] RamanujanPetersson.EtCompact.GalTrE.hasExtEt

theorem solution
    (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (hΛfin : Finite Λ)
    (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (S : Scheme.{0}) [IsNoetherian S] (gS : S ⟶ Spec (.of K)) [LocallyOfFiniteType gS]
    (π : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶ Spec (.of K))
    (hπ : π = Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))))
    (T : ℕ → Σ Y : Scheme.{0}, Y ⟶ S)
    (hT0 : T 0 = ⟨pullback π gS, pullback.snd π gS⟩)
    (hTs : ∀ k, T (k + 1) =
      ⟨pullback π ((T k).2 ≫ gS), pullback.snd π ((T k).2 ≫ gS) ≫ (T k).2⟩)
    (n : ℕ) {X₀ Z₀ : Scheme.{0}} (j₀ : X₀ ⟶ Z₀) [IsOpenImmersion j₀]
    (i₀ : Z₀ ⟶ (T n).1) [IsClosedImmersion i₀] (f₀ : X₀ ⟶ S) (hf₀ : f₀ = j₀ ≫ i₀ ≫ (T n).2)
    {Y Z P : Scheme.{0}} (j : Y ⟶ Z) [IsOpenImmersion j] (i : Z ⟶ P) [IsClosedImmersion i]
    (p : P ⟶ S) [IsProper p] (g : Y ⟶ S) (hg : g = j ≫ i ≫ p)
    (jB : pullback f₀ g ⟶ pullback (i₀ ≫ (T n).2) g) [IsOpenImmersion jB]
    (hjB : jB ≫ pullback.fst (i₀ ≫ (T n).2) g = pullback.fst f₀ g ≫ j₀ ∧
      jB ≫ pullback.snd (i₀ ≫ (T n).2) g = pullback.snd f₀ g)
    (iB : pullback (i₀ ≫ (T n).2) g ⟶ pullback (T n).2 g) [IsClosedImmersion iB]
    (hiB : iB ≫ pullback.fst (T n).2 g = pullback.fst (i₀ ≫ (T n).2) g ≫ i₀ ∧
      iB ≫ pullback.snd (T n).2 g = pullback.snd (i₀ ≫ (T n).2) g)
    (jP : pullback f₀ g ⟶ pullback (i₀ ≫ (T n).2) (i ≫ p)) [IsOpenImmersion jP]
    (hjP : jP ≫ pullback.fst (i₀ ≫ (T n).2) (i ≫ p) = pullback.fst f₀ g ≫ j₀ ∧
      jP ≫ pullback.snd (i₀ ≫ (T n).2) (i ≫ p) = pullback.snd f₀ g ≫ j)
    (iP : pullback (i₀ ≫ (T n).2) (i ≫ p) ⟶ pullback (T n).2 p) [IsClosedImmersion iP]
    (hiP : iP ≫ pullback.fst (T n).2 p = pullback.fst (i₀ ≫ (T n).2) (i ≫ p) ≫ i₀ ∧
      iP ≫ pullback.snd (T n).2 p = pullback.snd (i₀ ≫ (T n).2) (i ≫ p) ≫ i)
    (EB : Y.Etale ⥤ (pullback (T n).2 g).Etale)
    (hEB : EB = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) (pullback.snd (T n).2 g))
    [EB.IsContinuous Y.smallEtaleTopology (pullback (T n).2 g).smallEtaleTopology]
    [(EB.sheafPushforwardContinuous (ModuleCat.{0} Λ) Y.smallEtaleTopology
      (pullback (T n).2 g).smallEtaleTopology).Additive]
    (EiB : (pullback (T n).2 g).Etale ⥤ (pullback (i₀ ≫ (T n).2) g).Etale)
    (hEiB : EiB = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) iB)
    [EiB.IsContinuous (pullback (T n).2 g).smallEtaleTopology
      (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology]
    (EjB : (pullback f₀ g).Etale ⥤ (pullback (i₀ ≫ (T n).2) g).Etale)
    (hEjB : EjB = MorphismProperty.Over.map (P := @Etale) ⊤ (inferInstance : Etale jB))
    [EjB.IsContinuous (pullback f₀ g).smallEtaleTopology (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology]
    [(EjB.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
      (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology).IsRightAdjoint]
    (Ei : P.Etale ⥤ Z.Etale) (hEi : Ei = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) i)
    [Ei.IsContinuous P.smallEtaleTopology Z.smallEtaleTopology]
    (Ej : Y.Etale ⥤ Z.Etale) (hEj : Ej = MorphismProperty.Over.map (P := @Etale) ⊤ (inferInstance : Etale j))
    [Ej.IsContinuous Y.smallEtaleTopology Z.smallEtaleTopology]
    [(Ej.sheafPushforwardContinuous (ModuleCat.{0} Λ) Y.smallEtaleTopology Z.smallEtaleTopology).IsRightAdjoint]
    (EiP : (pullback (T n).2 p).Etale ⥤ (pullback (i₀ ≫ (T n).2) (i ≫ p)).Etale)
    (hEiP : EiP = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) iP)
    [EiP.IsContinuous (pullback (T n).2 p).smallEtaleTopology
      (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology]
    (EjP : (pullback f₀ g).Etale ⥤ (pullback (i₀ ≫ (T n).2) (i ≫ p)).Etale)
    (hEjP : EjP = MorphismProperty.Over.map (P := @Etale) ⊤ (inferInstance : Etale jP))
    [EjP.IsContinuous (pullback f₀ g).smallEtaleTopology
      (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology]
    [(EjP.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
      (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology).IsRightAdjoint]
    (F : Sheaf (pullback f₀ g).smallEtaleTopology (ModuleCat.{0} Λ))
    (hF : IsZero
      (((EB.sheafPushforwardContinuous (ModuleCat.{0} Λ) Y.smallEtaleTopology
              (pullback (T n).2 g).smallEtaleTopology).rightDerived 0).obj
              ((EiB.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback (T n).2 g).smallEtaleTopology
                (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology).obj
                ((EjB.sheafPullback (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
                  (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology).obj F)))) :
    Subsingleton (Abelian.Ext ((constantSheaf (pullback (T n).2 p).smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ))
        ((EiP.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback (T n).2 p).smallEtaleTopology
          (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology).obj
          ((EjP.sheafPullback (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
            (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology).obj F)) 0 : Type) ∧
    Nonempty
      ((Abelian.Ext ((constantSheaf P.smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ))
        ((Ei.sheafPushforwardContinuous (ModuleCat.{0} Λ) P.smallEtaleTopology Z.smallEtaleTopology).obj
          ((Ej.sheafPullback (ModuleCat.{0} Λ) Y.smallEtaleTopology Z.smallEtaleTopology).obj
            (((EB.sheafPushforwardContinuous (ModuleCat.{0} Λ) Y.smallEtaleTopology
              (pullback (T n).2 g).smallEtaleTopology).rightDerived 1).obj
              ((EiB.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback (T n).2 g).smallEtaleTopology
                (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology).obj
                ((EjB.sheafPullback (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
                  (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology).obj F))))) 0 : Type) ≃+
      (Abelian.Ext ((constantSheaf (pullback (T n).2 p).smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ))
        ((EiP.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback (T n).2 p).smallEtaleTopology
          (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology).obj
          ((EjP.sheafPullback (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
            (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology).obj F)) 1 : Type)) := by
  exact solution_aux K Λ hΛfin l hl hlK m hΛ S gS π hπ T hT0 hTs n j₀ i₀ f₀ hf₀ j i p g hg jB hjB iB hiB jP hjP iP hiP
    EB hEB EiB hEiB EjB hEjB Ei hEi Ej hEj EiP hEiP EjP hEjP F hF
