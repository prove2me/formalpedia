-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_purityLocal
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:30:46.939672+00:00
-- url     : https://prove2.me/submissions/6988430b-f71b-4a74-8b13-7c9d90a2481c

import Definitions.hex_b5.hex_59.Def_HodgeComputerFormal_CechDeRham_PurityLocal_Prep
import Theorems.hex_2b.hex_cc.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_purityLocal_affine

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u v

section OpenAndCoverPurityProof

private theorem H_dR_support_vanish_of_permRegular_affine
    {K : Type u} [Field K] [CharZero K]
    {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K))
    (hTop : IsAffineOpen (⊤ : X.Opens))
    {c : ℕ} (t : Fin c → Sec sX ⊤)
    (hreg : IsPermRegular (Sec sX ⊤) t) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) (Sec sX ⊤) (KaehlerDifferential K (Sec sX ⊤)))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K (Sec sX ⊤) (t i))
    {U : X.Opens} (hUeq : U = basicOpenSup sX t)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (n : ℤ) (hn : n < 2 * (c : ℤ)) :
    Subsingleton (H_dR_support (j := U.ι) (sX := sX) rfl hX hU n) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_purityLocal_affine sX hTop t hreg b hb hUeq hX hU n hn

variable {K : Type u} [Field K] [CharZero K]

/-- Transport `H_dR_support_vanish_of_permRegular_affine` to a principal basic open `X.basicOpen g`
inside an affine open `V` via `IsPermRegular.localization_away` and `Algebra.FormallyEtale.of_isLocalization`. -/
private theorem H_dR_support_vanish_of_permRegular_basicOpen {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W V : X.Opens} (hV : IsAffineOpen V)
    {c : ℕ} (t : Fin c → Sec sX V) (hreg : IsPermRegular (Sec sX V) t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) (Sec sX V) (KaehlerDifferential K (Sec sX V)))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K (Sec sX V) (t i))
    (hWV : W ⊓ V = ⨆ i : Fin c, X.basicOpen (secToΓ sX V (t i)))
    (g : Sec sX V)
    (hD : Nonempty (FinAffineCover (X.basicOpen (secToΓ sX V g)).toScheme))
    (hWD : Nonempty (FinAffineCover (W ⊓ X.basicOpen (secToΓ sX V g)).toScheme))
    (n : ℤ) (hn : n < 2 * (c : ℤ)) :
    Subsingleton (H_dR_support
      (j := X.homOfLE (inf_le_right : W ⊓ X.basicOpen (secToΓ sX V g) ≤ X.basicOpen (secToΓ sX V g)))
      (sX := (X.basicOpen (secToΓ sX V g)).ι ≫ sX)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hD hWD n) := by
  let D : X.Opens := X.basicOpen (secToΓ sX V g)
  have hDV : D ≤ V := X.basicOpen_le (secToΓ sX V g)
  have hDaff : IsAffineOpen D := hV.basicOpen (secToΓ sX V g)
  have hDtop : D.ι ⁻¹ᵁ D = (⊤ : D.toScheme.Opens) := by
    apply Opens.ext; ext x; exact ⟨fun _ => trivial, fun _ => x.2⟩
  let eSecD : Sec sX D ≃ₐ[K] Sec (D.ι ≫ sX) ⊤ :=
    (openImmersionSecEquivLocal sX D D (le_refl D)).trans (secEqEquiv (D.ι ≫ sX) hDtop)
  let φ : Sec sX V →ₐ[K] Sec (D.ι ≫ sX) ⊤ := eSecD.toAlgHom.comp (secRes sX hDV)
  let algVD : Algebra (Sec sX V) (Sec (D.ι ≫ sX) ⊤) := φ.toRingHom.toAlgebra
  let _ := algVD
  have _ : IsScalarTower K (Sec sX V) (Sec (D.ι ≫ sX) ⊤) :=
    IsScalarTower.of_algebraMap_eq fun k => (φ.commutes k).symm
  have _ : IsLocalization.Away g (Sec (D.ι ≫ sX) ⊤) := by
    let alg0 : Algebra (Sec sX V) (Sec sX D) :=
      (X.presheaf.map (homOfLE hDV).op).hom.toAlgebra
    let _ := alg0
    have hL0 : IsLocalization.Away g (Sec sX D) :=
      hV.isLocalization_basicOpen (secToΓ sX V g)
    let eA : Sec sX D ≃ₐ[Sec sX V] Sec (D.ι ≫ sX) ⊤ :=
      { toRingEquiv := eSecD.toRingEquiv
        commutes' := fun _ => rfl }
    exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers g) eA
  let tD : Fin c → Sec (D.ι ≫ sX) ⊤ := fun i => φ (t i)
  have hregD : IsPermRegular (Sec (D.ι ≫ sX) ⊤) tD := hreg.localization_away g (Sec (D.ι ≫ sX) ⊤)
  have _ : Algebra.FormallyEtale (Sec sX V) (Sec (D.ι ≫ sX) ⊤) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := Sec (D.ι ≫ sX) ⊤) (Submonoid.powers g)
  let bD : Module.Basis (Fin c ⊕ ι) (Sec (D.ι ≫ sX) ⊤) (KaehlerDifferential K (Sec (D.ι ≫ sX) ⊤)) :=
    (b.baseChange (Sec (D.ι ≫ sX) ⊤)).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (Sec sX V) (Sec (D.ι ≫ sX) ⊤))
  have hbD : ∀ i : Fin c, bD (Sum.inl i) = KaehlerDifferential.D K (Sec (D.ι ≫ sX) ⊤) (tD i) := by
    intro i
    simp only [bD, Module.Basis.map_apply, Module.Basis.baseChange_apply, hb i]
    have h1 := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap K
      (Sec sX V) (Sec (D.ι ≫ sX) ⊤) (t i)
    exact ((LinearEquiv.symm_apply_eq _).mp h1).symm
  let U_D : D.toScheme.Opens := D.ι ⁻¹ᵁ (W ⊓ D)
  have hUD_eq : U_D = basicOpenSup (D.ι ≫ sX) tD := by
    apply Opens.ext; ext x
    change x ∈ U_D ↔ x ∈ ⨆ i : Fin c, D.toScheme.basicOpen (secToΓ (D.ι ≫ sX) ⊤ (tD i))
    rw [Opens.mem_iSup]
    have hWD_eq : W ⊓ D = ⨆ i : Fin c, X.basicOpen (secToΓ sX D (secRes sX hDV (t i))) := by
      have h1 : W ⊓ D = (W ⊓ V) ⊓ D := by
        apply Opens.ext; ext z; change (z ∈ W ∧ z ∈ D) ↔ ((z ∈ W ∧ z ∈ V) ∧ z ∈ D)
        exact ⟨fun ⟨hw, hd⟩ => ⟨⟨hw, hDV hd⟩, hd⟩, fun ⟨⟨hw, _⟩, hd⟩ => ⟨hw, hd⟩⟩
      rw [h1, hWV]
      apply Opens.ext; ext z
      change (z ∈ ⨆ i : Fin c, X.basicOpen (secToΓ sX V (t i)) ∧ z ∈ D) ↔
        z ∈ ⨆ i : Fin c, X.basicOpen (secToΓ sX D (secRes sX hDV (t i)))
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨⟨i, hi⟩, hd⟩
        refine ⟨i, ?_⟩
        change z ∈ X.basicOpen (X.presheaf.map (homOfLE hDV).op (secToΓ sX V (t i)))
        rw [Scheme.basicOpen_res]
        exact ⟨hd, hi⟩
      · rintro ⟨i, hi⟩
        change z ∈ X.basicOpen (X.presheaf.map (homOfLE hDV).op (secToΓ sX V (t i))) at hi
        rw [Scheme.basicOpen_res] at hi
        exact ⟨⟨i, hi.2⟩, hi.1⟩
    have hmem_basic : ∀ i : Fin c,
        x ∈ D.toScheme.basicOpen (secToΓ (D.ι ≫ sX) ⊤ (tD i)) ↔
          x.1 ∈ X.basicOpen (secToΓ sX D (secRes sX hDV (t i))) := by
      intro i
      have htD_app : secToΓ (D.ι ≫ sX) ⊤ (tD i) =
          D.ι.appLE D ⊤ (le_of_eq hDtop.symm) (secToΓ sX D (secRes sX hDV (t i))) := by
        change secEqEquiv (D.ι ≫ sX) hDtop
            (secPullback (f := D.ι) (sY := sX) rfl (le_refl (D.ι ⁻¹ᵁ D)) (secRes sX hDV (t i))) = _
        have haux : ∀ (O : D.toScheme.Opens) (hO : D.ι ⁻¹ᵁ D = O) (hle : O ≤ D.ι ⁻¹ᵁ D),
            secEqEquiv (D.ι ≫ sX) hO
              (secPullback (f := D.ι) (sY := sX) rfl (le_refl (D.ι ⁻¹ᵁ D)) (secRes sX hDV (t i))) =
            (D.ι.appLE D O hle).hom (secToΓ sX D (secRes sX hDV (t i))) := by
          intro O hO hle; subst hO; rfl
        exact haux ⊤ hDtop (le_of_eq hDtop.symm)
      rw [htD_app, Scheme.Hom.appLE]
      change x ∈ D.toScheme.basicOpen
          (D.toScheme.presheaf.map (homOfLE (le_of_eq hDtop.symm)).op
            (D.ι.app D (secToΓ sX D (secRes sX hDV (t i))))) ↔ _
      rw [Scheme.basicOpen_res, top_inf_eq]
      have hpre := congrArg (fun O : D.toScheme.Opens => x ∈ O)
        (Scheme.preimage_basicOpen D.ι (secToΓ sX D (secRes sX hDV (t i))))
      exact (iff_of_eq hpre).symm
    simp_rw [hmem_basic]
    have hpt : x ∈ U_D ↔ x.1 ∈ W ⊓ D := Iff.rfl
    rw [hpt, hWD_eq]
    simp only [Opens.mem_iSup]
  have hTopD : IsAffineOpen (⊤ : D.toScheme.Opens) := by
    rw [← D.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_top_eq_opensRange,
        Scheme.Opens.opensRange_ι]
    exact hDaff
  let eU := preimageOpensIsoLocal (inf_le_right : W ⊓ D ≤ D)
  have hUD_cov : Nonempty (FinAffineCover U_D.toScheme) := ⟨pullbackIsoCover (Classical.choice hWD) eU⟩
  have hvanD := H_dR_support_vanish_of_permRegular_affine (D.ι ≫ sX) hTopD tD hregD bD hbD hUD_eq hD hUD_cov n hn
  let iso := H_dR_support_iso
    (sX₁ := D.ι ≫ sX) (sX₂ := D.ι ≫ sX)
    (sU₁ := U_D.ι ≫ D.ι ≫ sX) (sU₂ := (W ⊓ D).ι ≫ sX)
    (j₁ := U_D.ι) (j₂ := X.homOfLE (inf_le_right : W ⊓ D ≤ D))
    rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (Iso.refl D.toScheme) eU (Category.id_comp _)
    (by rw [← Category.assoc, preimageOpensIsoLocal_hom_fac, Category.assoc])
    (by simp only [Iso.refl_hom, Category.comp_id]; exact preimageOpensIsoLocal_hom_homOfLE _)
    hD hD hUD_cov hWD n
  exact @Equiv.subsingleton _ _ iso.toEquiv hvanD

/-- **Arbitrary Affine Sub-Open Purity:**
If `V : X.Opens` is an affine open carrying a permutably regular sequence `t : Fin c → Sec sX V`
with `W ⊓ V = ⨆ i, X.basicOpen (t i)` and a free `Ω¹_{Sec(V)/K}`-basis extending `dt_i`,
then EVERY affine open `O ≤ V` satisfies `H^n_{O \ (W ⊓ O)}(O) = 0` for all `n < 2 * c`! -/
theorem H_dR_support_vanish_of_permRegular_open {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W V : X.Opens} (hV : IsAffineOpen V)
    {c : ℕ} (t : Fin c → Sec sX V) (hreg : IsPermRegular (Sec sX V) t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) (Sec sX V) (KaehlerDifferential K (Sec sX V)))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K (Sec sX V) (t i))
    (hWV : W ⊓ V = ⨆ i : Fin c, X.basicOpen (secToΓ sX V (t i)))
    {O : X.Opens} (hOaff : IsAffineOpen O) (hOV : O ≤ V)
    (hO : Nonempty (FinAffineCover O.toScheme))
    (hWO : Nonempty (FinAffineCover (W ⊓ O).toScheme))
    (n : ℤ) (hn : n < 2 * (c : ℤ)) :
    Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
      (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO n) := by
  classical
  have hpt : ∀ x : O, ∃ f : Γ(X, V), X.basicOpen f ≤ O ∧ (x : X) ∈ X.basicOpen f :=
    fun x => hV.exists_basicOpen_le x (hOV x.2)
  choose fpt hfpt_le hfpt_mem using hpt
  have hcov_set : (O : Set X) ⊆ ⋃ x : O, (X.basicOpen (fpt x) : Set X) :=
    fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hfpt_mem ⟨z, hz⟩⟩
  obtain ⟨F, hF⟩ := hOaff.isCompact.elim_finite_subcover
    (fun x : O => (X.basicOpen (fpt x) : Set X))
    (fun x => (X.basicOpen (fpt x)).isOpen) hcov_set
  let m := F.card
  let eF : Fin m ≃ F := (finCongr (Fintype.card_coe F).symm).trans (Fintype.equivFin F).symm
  let r : Fin m → Sec sX V := fun j => (secToΓ sX V).symm (fpt (eF j).1)
  have hr_le : ∀ j : Fin m, X.basicOpen (secToΓ sX V (r j)) ≤ O := fun j => by
    simp only [r, RingEquiv.apply_symm_apply]; exact hfpt_le (eF j).1
  have hr_cov : ⨆ j : Fin m, X.basicOpen (secToΓ sX V (r j)) = O := by
    apply Opens.ext; ext z
    change z ∈ ⨆ j : Fin m, X.basicOpen (secToΓ sX V (r j)) ↔ z ∈ O
    rw [Opens.mem_iSup]
    constructor
    · rintro ⟨j, hj⟩; exact hr_le j hj
    · intro hz
      obtain ⟨x, hxF, hzx⟩ := Set.mem_iUnion₂.mp (hF hz)
      refine ⟨eF.symm ⟨x, hxF⟩, ?_⟩
      dsimp only [r]
      rw [RingEquiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hzx
  let WO : O.toScheme.Opens := O.ι ⁻¹ᵁ (W ⊓ O)
  let B : Fin m → O.toScheme.Opens := fun j => O.ι ⁻¹ᵁ X.basicOpen (secToΓ sX V (r j))
  have hBcov : WO ⊔ ⨆ j : Fin m, B j = ⊤ := by
    apply Opens.ext; ext x
    refine ⟨fun _ => trivial, fun _ => Or.inr ?_⟩
    have hx : x.1 ∈ ⨆ j : Fin m, X.basicOpen (secToΓ sX V (r j)) := by rw [hr_cov]; exact x.2
    rw [Opens.mem_iSup] at hx
    obtain ⟨j, hj⟩ := hx
    exact Opens.mem_iSup.mpr ⟨j, hj⟩
  have hBaff : ∀ j : Fin m, IsAffineOpen (B j) := fun j => by
    rw [← O.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Opens.opensRange_ι, inf_eq_right.mpr (hr_le j)]
    exact hV.basicOpen (secToΓ sX V (r j))
  let eWO := preimageOpensIsoLocal (inf_le_right : W ⊓ O ≤ O)
  have hWO_cov : Nonempty (FinAffineCover WO.toScheme) := ⟨pullbackIsoCover (Classical.choice hWO) eWO⟩
  have hvanO : Subsingleton (H_dR_support (j := WO.ι) (sX := O.ι ≫ sX) rfl hO hWO_cov n) := by
    refine H_dR_support_vanish_of_cover (O.ι ≫ sX) B hBcov hO hWO_cov
      (fun j => ⟨FinAffineCover.ofIsAffineOpen (hBaff j)⟩) (2 * (c : ℤ)) ?_ n hn
    intro s hs Os hOs hWOs d hd
    let g : Sec sX V := prodSub r s
    let D : X.Opens := X.basicOpen (secToΓ sX V g)
    have hD_eq : D = s.inf (fun j => X.basicOpen (secToΓ sX V (r j))) :=
      basicOpen_prodSub sX r s hs
    have hD_le : D ≤ O := by
      obtain ⟨j₀, hj₀⟩ := hs
      rw [hD_eq]
      exact (Finset.inf_le hj₀).trans (hr_le j₀)
    have hOs_eq : Os = O.ι ⁻¹ᵁ D := by
      apply Opens.ext; ext x
      dsimp only [Os]
      rw [hD_eq]
      change x ∈ s.inf B ↔ x.1 ∈ s.inf (fun j => X.basicOpen (secToΓ sX V (r j)))
      rw [mem_finset_inf_opens, mem_finset_inf_opens]; rfl
    have hDaff : IsAffineOpen D := hV.basicOpen (secToΓ sX V g)
    have hD_cov : Nonempty (FinAffineCover D.toScheme) := ⟨FinAffineCover.ofIsAffineOpen hDaff⟩
    have hWD_cov : Nonempty (FinAffineCover (W ⊓ D).toScheme) := by
      have hWD_eq : W ⊓ D = ⨆ i : Fin c, X.basicOpen (secToΓ sX D (secRes sX (X.basicOpen_le _) (t i))) := by
        have h1 : W ⊓ D = (W ⊓ V) ⊓ D := by
          apply Opens.ext; ext z; change (z ∈ W ∧ z ∈ D) ↔ ((z ∈ W ∧ z ∈ V) ∧ z ∈ D)
          exact ⟨fun ⟨hw, hd'⟩ => ⟨⟨hw, X.basicOpen_le _ hd'⟩, hd'⟩, fun ⟨⟨hw, _⟩, hd'⟩ => ⟨hw, hd'⟩⟩
        rw [h1, hWV]
        apply Opens.ext; ext z
        change (z ∈ ⨆ i : Fin c, X.basicOpen (secToΓ sX V (t i)) ∧ z ∈ D) ↔
          z ∈ ⨆ i : Fin c, X.basicOpen (secToΓ sX D (secRes sX (X.basicOpen_le _) (t i)))
        simp only [Opens.mem_iSup]
        constructor
        · rintro ⟨⟨i, hi⟩, hd'⟩
          refine ⟨i, ?_⟩
          change z ∈ X.basicOpen (X.presheaf.map (homOfLE (X.basicOpen_le _)).op (secToΓ sX V (t i)))
          rw [Scheme.basicOpen_res]; exact ⟨hd', hi⟩
        · rintro ⟨i, hi⟩
          change z ∈ X.basicOpen (X.presheaf.map (homOfLE (X.basicOpen_le _)).op (secToΓ sX V (t i))) at hi
          rw [Scheme.basicOpen_res] at hi; exact ⟨⟨i, hi.2⟩, hi.1⟩
      exact ⟨FinAffineCover.ofOpensFamily
        (fun i : Fin c => X.basicOpen (secToΓ sX D (secRes sX (X.basicOpen_le _) (t i))))
        (fun i => by
          rw [hWD_eq]
          exact le_iSup (fun j : Fin c => X.basicOpen (secToΓ sX D (secRes sX (X.basicOpen_le _) (t j)))) i)
        (fun i => hDaff.basicOpen _) hWD_eq.symm⟩
    have hvanD := H_dR_support_vanish_of_permRegular_basicOpen sX hV t hreg b hb hWV g hD_cov hWD_cov d hd
    have hWOs_eq : WO ⊓ Os = O.ι ⁻¹ᵁ (W ⊓ D) := by
      rw [hOs_eq]; apply Opens.ext; ext z
      change (z.1 ∈ W ∧ z.1 ∈ O) ∧ z.1 ∈ D ↔ z.1 ∈ W ∧ z.1 ∈ D
      exact ⟨fun ⟨⟨hw, _⟩, hd'⟩ => ⟨hw, hd'⟩, fun ⟨hw, hd'⟩ => ⟨⟨hw, hD_le hd'⟩, hd'⟩⟩
    let eOs : Os.toScheme ≅ D.toScheme :=
      IsOpenImmersion.isoOfRangeEq (Os.ι ≫ O.ι) D.ι (by
        have hr : (Os.ι ≫ O.ι).opensRange = D.ι.opensRange := by
          rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, hOs_eq,
              Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
              Scheme.Opens.opensRange_ι, inf_eq_right.mpr hD_le]
        exact (Scheme.Hom.coe_opensRange _).symm.trans
          ((congrArg (fun S : X.Opens => (S : Set X)) hr).trans (Scheme.Hom.coe_opensRange _)))
    let eWOs : (WO ⊓ Os).toScheme ≅ (W ⊓ D).toScheme :=
      IsOpenImmersion.isoOfRangeEq ((WO ⊓ Os).ι ≫ O.ι) (W ⊓ D).ι (by
        have hr : ((WO ⊓ Os).ι ≫ O.ι).opensRange = (W ⊓ D).ι.opensRange := by
          rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, hWOs_eq,
              Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
              Scheme.Opens.opensRange_ι, inf_eq_right.mpr (inf_le_right.trans hD_le)]
        exact (Scheme.Hom.coe_opensRange _).symm.trans
          ((congrArg (fun S : X.Opens => (S : Set X)) hr).trans (Scheme.Hom.coe_opensRange _)))
    let iso := H_dR_support_iso
      (sX₁ := Os.ι ≫ O.ι ≫ sX) (sX₂ := D.ι ≫ sX)
      (sU₁ := (WO ⊓ Os).ι ≫ O.ι ≫ sX) (sU₂ := (W ⊓ D).ι ≫ sX)
      (j₁ := O.toScheme.homOfLE (inf_le_right : WO ⊓ Os ≤ Os))
      (j₂ := X.homOfLE (inf_le_right : W ⊓ D ≤ D))
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      eOs eWOs
      (by rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc])
      (by rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc])
      (by rw [← cancel_mono D.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
          IsOpenImmersion.isoOfRangeEq_hom_fac, IsOpenImmersion.isoOfRangeEq_hom_fac,
          ← Category.assoc, Scheme.homOfLE_ι])
      hOs hD_cov hWOs hWD_cov d
    exact @Equiv.subsingleton _ _ iso.symm.toEquiv hvanD
  let isoO := H_dR_support_iso
    (sX₁ := O.ι ≫ sX) (sX₂ := O.ι ≫ sX)
    (sU₁ := WO.ι ≫ O.ι ≫ sX) (sU₂ := (W ⊓ O).ι ≫ sX)
    (j₁ := WO.ι) (j₂ := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
    rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (Iso.refl O.toScheme) eWO (Category.id_comp _)
    (by rw [← Category.assoc, preimageOpensIsoLocal_hom_fac, Category.assoc])
    (by simp only [Iso.refl_hom, Category.comp_id]; exact preimageOpensIsoLocal_hom_homOfLE _)
    hO hO hWO_cov hWO n
  exact @Equiv.subsingleton _ _ isoO.toEquiv hvanO

/-- **Global Finite-Chart Local Complete-Intersection Purity:**
If `W ⊔ ⨆ i : Fin m, V i = ⊤` on a separated `K`-scheme `X` (over a char-0 field `K`) with each
`V i` affine, and on each `V i` the open `W ⊓ V i` is cut out by a permutably regular length-`c`
sequence whose differentials extend to a free `Ω¹`-basis of `V i`, then `H^n_{X \ W}(X) = 0`
for all `n < 2 * c`! -/
theorem H_dR_support_vanish_of_permRegular_cover {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} {m c : ℕ} (V : Fin m → X.Opens)
    (hVaff : ∀ i, IsAffineOpen (V i)) (hcov : W ⊔ ⨆ i, V i = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (hchart : ∀ i : Fin m, ∃ (t : Fin c → Sec sX (V i)),
      IsPermRegular (Sec sX (V i)) t ∧
      (W ⊓ V i = ⨆ j : Fin c, X.basicOpen (secToΓ sX (V i) (t j))) ∧
      ∃ (r : ℕ) (b : Module.Basis (Fin c ⊕ Fin r) (Sec sX (V i)) (KaehlerDifferential K (Sec sX (V i)))),
        ∀ j : Fin c, b (Sum.inl j) = KaehlerDifferential.D K (Sec sX (V i)) (t j))
    (n : ℤ) (hn : n < 2 * (c : ℤ)) :
    Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) := by
  refine H_dR_support_vanish_of_affine_cover sX V hVaff hcov hX hW (2 * (c : ℤ)) ?_ n hn
  intro O hOaff ⟨i, hOV⟩ hO hWO d hd
  obtain ⟨t, hreg, hWV, r, b, hb⟩ := hchart i
  let _ : LinearOrder (Fin c ⊕ Fin r) :=
    LinearOrder.lift' (finSumFinEquiv (m := c) (n := r)) finSumFinEquiv.injective
  exact H_dR_support_vanish_of_permRegular_open sX (hVaff i) t hreg b hb hWV hOaff hOV hO hWO d hd

end OpenAndCoverPurityProof

end HodgeComputer.CechDeRham

end

universe u v

theorem solution : HodgeComputer.CechDeRham.PurityLocalBundle.{u, v} where
  H_dR_support_vanish_of_permRegular_open := fun {_} _ _ {_} _ sX {_ _} hV {_} t hreg {_} _ b hb hWV {_} hOaff hOV hO hWO n hn =>
    HodgeComputer.CechDeRham.H_dR_support_vanish_of_permRegular_open sX hV t hreg b hb hWV hOaff hOV hO hWO n hn
  H_dR_support_vanish_of_permRegular_cover := fun {_} _ _ {_} _ sX {_ _ _} V hVaff hcov hX hW hchart n hn =>
    HodgeComputer.CechDeRham.H_dR_support_vanish_of_permRegular_cover sX V hVaff hcov hX hW hchart n hn
