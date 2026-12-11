-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P93.lemma_2_9
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:15:09.92883+00:00
-- url     : https://prove2.me/submissions/57c5c9da-8de4-42a9-9269-86a4eb916ea2

import Definitions.hex_cf.hex_cd.Def_QAlgorithms_Papers_Independent_Intakethird100_P93

open scoped Topology

universe u

namespace QAlgorithms.Papers.Independent.Intakethird100.P93


variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (C : CrossedModule G H)

/-- Auxiliary: generalised lane-62 `lemma_2_9` descent, sequence as in lane62 draft. -/
theorem lemma_2_9_aux {X : Type u} [TopologicalSpace X] (B : Bispace C X) :
    ∃ R : RightAction (G ⧸ C.t.ker) (OrbitSpace B.right C.t.ker),
      IsRightTorsor R ∧
      ∃ psi : C(OrbitSpace B.right C.t.ker, H),
        (∀ x g, R.act (orbitClass B.right C.t.ker x)
          (QuotientGroup.mk g) = orbitClass B.right C.t.ker (B.right.act x g)) ∧
        (∀ x, psi (orbitClass B.right C.t.ker x) = B.psi x) ∧
        (∀ q k, psi (R.act q k) = psi q * QuotientGroup.kerLift C.t k) := by
  classical
  -- F on representatives (lane62)
  set F : X × G → OrbitSpace B.right C.t.ker :=
    fun z => orbitClass B.right C.t.ker (B.right.act z.1 z.2) with hFdef
  have hFcont : Continuous F := continuous_quot_mk.comp B.right.continuous_act
  have hresp_co : ∀ (x : X) (a b : G), a⁻¹ * b ∈ C.t.ker → F (x, a) = F (x, b) := by
    intro x a b hab
    apply Quot.sound
    refine ⟨⟨a⁻¹ * b, hab⟩, ?_⟩
    show B.right.act x b = B.right.act (B.right.act x a) (a⁻¹ * b)
    rw [B.right.act_mul]
    congr 1
    group
  have hresp_orb : ∀ (g : G) (a b : X),
      (∃ u : C.t.ker, b = B.right.act a u.val) → F (a, g) = F (b, g) := by
    intro g a b hab
    obtain ⟨u, hu⟩ := hab
    have hmem : g⁻¹ * u.val * g ∈ C.t.ker := by
      have h1 : C.t (g⁻¹ * u.val * g) = 1 := by
        rw [map_mul, map_mul, map_inv, (C.t.mem_ker).mp u.2]
        simp
      exact (C.t.mem_ker).mpr h1
    apply Quot.sound
    refine ⟨⟨g⁻¹ * u.val * g, hmem⟩, ?_⟩
    show B.right.act b g = B.right.act (B.right.act a g) (g⁻¹ * u.val * g)
    rw [hu, B.right.act_mul, B.right.act_mul]
    congr 1
    group
  -- ActQ: descend in both variables via Quotient.lift on indices
  set actQ : OrbitSpace B.right C.t.ker → (G ⧸ C.t.ker) →
      OrbitSpace B.right C.t.ker := fun q k =>
    Quot.lift (fun x => Quotient.lift (fun g => Quot.mk _ (B.right.act x g))
      (fun a b hab => hresp_co x a b (by simpa [QuotientGroup.leftRel_apply] using hab)) k)
      (fun a b hab => by
        obtain ⟨u, hu⟩ := hab
        induction k using QuotientGroup.induction_on with
        | _ g =>
          show (orbitClass B.right C.t.ker (B.right.act a g) :
            OrbitSpace B.right C.t.ker) =
            orbitClass B.right C.t.ker (B.right.act b g)
          exact hresp_orb g a b ⟨u, hu⟩) q with hactQ
  have hactQ_class : ∀ x g, actQ (orbitClass B.right C.t.ker x)
      (QuotientGroup.mk g) = orbitClass B.right C.t.ker (B.right.act x g) :=
    fun x g => rfl
  -- psiQ
  set psiQ : OrbitSpace B.right C.t.ker → H := Quot.lift (fun x => B.psi x) (by
    intro a b hab
    obtain ⟨k, hk⟩ := hab
    rw [hk, B.equivariant, (C.t.mem_ker).mp k.2, mul_one]) with hpsiQ
  have hpsiQ_class : ∀ x, psiQ (orbitClass B.right C.t.ker x) = B.psi x :=
    fun x => rfl
  have hpsi_cont : Continuous psiQ := continuous_quot_lift _ B.psi.continuous
  -- orbit-class saturation is a union of ker-translates: EqvGen collapses to one step
  have hchain : ∀ a b : X, Relation.EqvGen
      (fun x y : X => ∃ k : C.t.ker, y = B.right.act x k.val) a b →
      ∃ k : C.t.ker, b = B.right.act a k.val := by
    intro a b h
    induction h with
    | rel x y hxy => exact hxy
    | refl x => exact ⟨1, by simp [B.right.act_one]⟩
    | symm x y _ ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k⁻¹, ?_⟩
      rw [hk, B.right.act_mul]
      simp [B.right.act_one]
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨k1, hk1⟩ := ih1
      obtain ⟨k2, hk2⟩ := ih2
      refine ⟨k1 * k2, ?_⟩
      rw [hk2, hk1, B.right.act_mul]
      rfl
  have hopen_orbit : IsOpenMap
      (orbitClass B.right C.t.ker : X → OrbitSpace B.right C.t.ker) := by
    intro U hU
    have hsat : (orbitClass B.right C.t.ker) ⁻¹'
        ((orbitClass B.right C.t.ker) '' U) =
        ⋃ k : C.t.ker, (fun x => B.right.act x k.val) '' U := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨x, hxU, hxy⟩
        have hgen := (Quot.eq).mp hxy
        obtain ⟨k, hk⟩ := hchain x y hgen
        exact ⟨k, x, hxU, hk.symm⟩
      · rintro ⟨k, x, hxU, rfl⟩
        refine ⟨x, hxU, ?_⟩
        apply Quot.sound
        exact ⟨k, rfl⟩
    rw [isOpen_coinduced]
    show IsOpen ((orbitClass B.right C.t.ker) ⁻¹' ((orbitClass B.right C.t.ker) '' U))
    rw [hsat]
    apply isOpen_iUnion
    intro k
    have hhomeo : Continuous (fun x : X => B.right.act x k.val) :=
      B.right.continuous_act.comp (continuous_id.prodMk continuous_const)
    -- right translation by k is a homeomorphism (inverse: by k⁻¹), hence open
    have hinv : Function.LeftInverse (fun x => B.right.act x k.val⁻¹)
        (fun x => B.right.act x k.val) := by
      intro x
      show B.right.act (B.right.act x k.val) k.val⁻¹ = x
      rw [B.right.act_mul]
      simp [B.right.act_one]
    have hopen : IsOpenMap (fun x => B.right.act x k.val) := by
      intro V hV
      have hcont_inv : Continuous (fun x => B.right.act x k.val⁻¹) :=
        B.right.continuous_act.comp (continuous_id.prodMk continuous_const)
      have hpre : (fun x => B.right.act x k.val) ⁻¹'
          ((fun x => B.right.act x k.val) '' V) = V := by
        ext y
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨x, hxV, hxy⟩
          have hthis : y = x := by
            have h1 : B.right.act (B.right.act y k.val) k.val⁻¹ =
                B.right.act (B.right.act x k.val) k.val⁻¹ :=
              congrArg (fun z => B.right.act z k.val⁻¹) hxy.symm
            have h2 : (fun z => B.right.act z k.val⁻¹)
                ((fun z => B.right.act z k.val) y) =
                (fun z => B.right.act z k.val⁻¹)
                ((fun z => B.right.act z k.val) x) := h1
            rw [hinv y, hinv x] at h2
            exact h2
          rw [hthis]
          exact hxV
        · intro hy
          exact ⟨y, hy, rfl⟩
      -- image is open iff preimage under inverse is open; use homeo-like argument:
      -- (act · k) '' V = (act · k⁻¹) ⁻¹' V
      have heq : (fun x => B.right.act x k.val) '' V =
          (fun x => B.right.act x k.val⁻¹) ⁻¹' V := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨x, hxV, rfl⟩
          show B.right.act (B.right.act x k.val) k.val⁻¹ ∈ V
          rw [B.right.act_mul]
          simp [B.right.act_one, hxV]
        · intro hy
          refine ⟨B.right.act y k.val⁻¹, hy, ?_⟩
          show B.right.act (B.right.act y k.val⁻¹) k.val = y
          rw [B.right.act_mul]
          simp [B.right.act_one]
      rw [heq]
      exact hV.preimage hcont_inv
    exact hopen U hU
  have hcont_actQ : Continuous (fun z : OrbitSpace B.right C.t.ker × (G ⧸ C.t.ker) =>
      actQ z.1 z.2) := by
    have hq1 : IsOpenQuotientMap
        (orbitClass B.right C.t.ker : X → OrbitSpace B.right C.t.ker) :=
      ⟨Quot.mk_surjective, continuous_quot_mk, hopen_orbit⟩
    have hq2 : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ C.t.ker) :=
      QuotientGroup.isOpenQuotientMap_mk
    have hprod := hq1.prodMap hq2
    rw [← hprod.continuous_comp_iff]
    -- (actQ ∘ Prod.map ...) (x,g) = F (x,g) definitionally
    exact hFcont
  -- right action axioms for actQ
  have hact_one : ∀ q, actQ q (1 : G ⧸ C.t.ker) = q := by
    intro q
    induction q using Quot.inductionOn with
    | _ x =>
      show actQ (orbitClass B.right C.t.ker x) (QuotientGroup.mk 1) =
        orbitClass B.right C.t.ker x
      have h1 : (QuotientGroup.mk (1 : G) : G ⧸ C.t.ker) = 1 := QuotientGroup.mk_one C.t.ker
      rw [hactQ_class, B.right.act_one]
  have hact_mul : ∀ q k₁ k₂, actQ (actQ q k₁) k₂ = actQ q (k₁ * k₂) := by
    intro q k₁ k₂
    induction q using Quot.inductionOn with
    | _ x =>
      induction k₁ using QuotientGroup.induction_on with
      | _ g₁ =>
        induction k₂ using QuotientGroup.induction_on with
        | _ g₂ =>
          show actQ (actQ (orbitClass B.right C.t.ker x) (QuotientGroup.mk g₁))
              (QuotientGroup.mk g₂) =
            actQ (orbitClass B.right C.t.ker x)
              (QuotientGroup.mk g₁ * QuotientGroup.mk g₂)
          rw [← QuotientGroup.mk_mul, hactQ_class, hactQ_class, hactQ_class,
            B.right.act_mul]
  set R : RightAction (G ⧸ C.t.ker) (OrbitSpace B.right C.t.ker) :=
    { act := actQ, continuous_act := hcont_actQ,
      act_one := hact_one, act_mul := hact_mul } with hR
  -- torsor: homeomorphism at [x0] from G ⧸ ker t to orbit space
  have htorsor : IsRightTorsor R := by
    refine ⟨⟨orbitClass B.right C.t.ker (Classical.choice B.torsor.1)⟩, ?_⟩
    intro q
    induction q using Quot.inductionOn with
    | _ x0 =>
      obtain ⟨eAct, heAct⟩ := B.torsor.2 x0
      -- descend eAct along G → G ⧸ ker t
      set eQ : (G ⧸ C.t.ker) → OrbitSpace B.right C.t.ker :=
        Quotient.lift (fun g => orbitClass B.right C.t.ker (eAct g))
          (fun a b hab => by
            have hmem : a⁻¹ * b ∈ C.t.ker := by simpa [QuotientGroup.leftRel_apply] using hab
            apply Quot.sound
            refine ⟨⟨a⁻¹ * b, hmem⟩, ?_⟩
            show eAct b = B.right.act (eAct a) (a⁻¹ * b)
            rw [heAct, heAct, B.right.act_mul]
            congr 1
            group) with heQ
      have heQ_class : ∀ g, eQ (QuotientGroup.mk g) =
          orbitClass B.right C.t.ker (eAct g) := fun g => rfl
      -- eQ is bijective: injective via torsor freeness + kerLift injectivity,
      -- surjective since eAct is surjective and orbitClass is surjective.
      have hinj : Function.Injective eQ := by
        intro k₁ k₂ hk
        induction k₁ using QuotientGroup.induction_on with
        | _ g₁ =>
          induction k₂ using QuotientGroup.induction_on with
          | _ g₂ =>
            have h : orbitClass B.right C.t.ker (eAct g₁) =
                orbitClass B.right C.t.ker (eAct g₂) := hk
            obtain ⟨k, hk'⟩ := hchain (eAct g₁) (eAct g₂) ((Quot.eq).mp h)
            rw [heAct, heAct] at hk'
            -- eAct (g₁ * k) = eAct g₂  ⟹  g₁ * k = g₂
            have hgg : g₁ * k.val = g₂ := by
              have h1 : eAct (g₁ * k.val) = eAct g₂ := by
                rw [heAct, heAct, ← B.right.act_mul]
                exact hk'.symm
              exact eAct.injective h1
            have ht : C.t g₂ = C.t g₁ := by
              rw [← hgg, map_mul, (C.t.mem_ker).mp k.2, mul_one]
            have hmk : (QuotientGroup.mk g₁ : G ⧸ C.t.ker) =
                QuotientGroup.mk g₂ := by
              rw [QuotientGroup.eq]
              have : g₁⁻¹ * g₂ = k.val := by
                rw [← hgg]
                group
              rw [this]
              exact k.2
            exact hmk
      have hsurj : Function.Surjective eQ := by
        intro q'
        induction q' using Quot.inductionOn with
        | _ y =>
          obtain ⟨g, hg⟩ := eAct.surjective y
          refine ⟨QuotientGroup.mk g, ?_⟩
          show eQ (QuotientGroup.mk g) = orbitClass B.right C.t.ker y
          rw [heQ_class, hg]
      -- eQ continuous (descend along open quotient G → G ⧸ ker t)
      have heQcont : Continuous eQ := by
        rw [← QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
        exact continuous_quot_mk.comp eAct.continuous
      -- inverse continuous: H⁻¹(q') = class of eAct.symm(y) for a representative y;
      -- continuity = descend along orbitClass (open quotient)
      set invQ : OrbitSpace B.right C.t.ker → (G ⧸ C.t.ker) :=
        Quot.lift (fun y => QuotientGroup.mk (eAct.symm y)) (by
          intro a b hab
          obtain ⟨k, hk⟩ := hab
          show (QuotientGroup.mk (eAct.symm a) : G ⧸ C.t.ker) =
            QuotientGroup.mk (eAct.symm b)
          have hsymm : eAct.symm b = eAct.symm a * k.val := by
            have harg : eAct (eAct.symm a * k.val) = b := by
              rw [heAct, ← B.right.act_mul, ← heAct (eAct.symm a),
                Homeomorph.apply_symm_apply, hk]
            exact (eAct.apply_eq_iff_eq_symm_apply.mp harg).symm
          rw [hsymm, QuotientGroup.mk_mul]
          have hkk : (QuotientGroup.mk k.val : G ⧸ C.t.ker) = 1 :=
            (QuotientGroup.eq_one_iff k.val).mpr k.2
          rw [hkk, mul_one]) with hinvQdef
      have hinvQ_class : ∀ y, invQ (orbitClass B.right C.t.ker y) =
          QuotientGroup.mk (eAct.symm y) := fun y => rfl
      have hinvcont : Continuous invQ := by
        have hq1 : IsOpenQuotientMap
            (orbitClass B.right C.t.ker : X → OrbitSpace B.right C.t.ker) :=
          ⟨Quot.mk_surjective, continuous_quot_mk, hopen_orbit⟩
        rw [← hq1.continuous_comp_iff]
        exact QuotientGroup.continuous_mk.comp eAct.symm.continuous
      refine ⟨{ toFun := eQ, invFun := invQ,
                left_inv := ?_, right_inv := ?_,
                continuous_toFun := heQcont, continuous_invFun := hinvcont }, ?_⟩
      · intro k₁
        induction k₁ using QuotientGroup.induction_on with
        | _ g =>
          show invQ (eQ (QuotientGroup.mk g)) = QuotientGroup.mk g
          rw [heQ_class, hinvQ_class, Homeomorph.symm_apply_apply]
      · intro q'
        induction q' using Quot.inductionOn with
        | _ y =>
          show eQ (invQ (orbitClass B.right C.t.ker y)) =
            orbitClass B.right C.t.ker y
          rw [hinvQ_class, heQ_class, Homeomorph.apply_symm_apply]
      · intro kk
        induction kk using QuotientGroup.induction_on with
        | _ g =>
          show eQ (QuotientGroup.mk g) =
            actQ (orbitClass B.right C.t.ker x0) (QuotientGroup.mk g)
          rw [heQ_class, hactQ_class, heAct]
  refine ⟨R, htorsor, ⟨psiQ, hpsi_cont⟩, ?_, ?_, ?_⟩
  · intro x g
    show actQ (orbitClass B.right C.t.ker x) (QuotientGroup.mk g) =
      orbitClass B.right C.t.ker (B.right.act x g)
    exact hactQ_class x g
  · intro x
    show psiQ (orbitClass B.right C.t.ker x) = B.psi x
    exact hpsiQ_class x
  · intro q k
    induction q using Quot.inductionOn with
    | _ x =>
      induction k using QuotientGroup.induction_on with
      | _ g =>
        show psiQ (actQ (orbitClass B.right C.t.ker x) (QuotientGroup.mk g)) =
          psiQ (orbitClass B.right C.t.ker x) *
            QuotientGroup.kerLift C.t (QuotientGroup.mk g)
        rw [hactQ_class, hpsiQ_class, hpsiQ_class, B.equivariant, QuotientGroup.kerLift_mk]

end QAlgorithms.Papers.Independent.Intakethird100.P93

theorem solution {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (C : QAlgorithms.Papers.Independent.Intakethird100.P93.CrossedModule G H)
    {X : Type u} [TopologicalSpace X]
    (B : QAlgorithms.Papers.Independent.Intakethird100.P93.Bispace C X) :
    ∃ R : QAlgorithms.Papers.Independent.Intakethird100.P93.RightAction
        (G ⧸ C.t.ker)
        (QAlgorithms.Papers.Independent.Intakethird100.P93.OrbitSpace B.right C.t.ker),
      QAlgorithms.Papers.Independent.Intakethird100.P93.IsRightTorsor R ∧
      ∃ psi : C(QAlgorithms.Papers.Independent.Intakethird100.P93.OrbitSpace B.right C.t.ker, H),
        (∀ x g, R.act (QAlgorithms.Papers.Independent.Intakethird100.P93.orbitClass B.right C.t.ker x)
          (QuotientGroup.mk g) =
          QAlgorithms.Papers.Independent.Intakethird100.P93.orbitClass B.right C.t.ker
            (B.right.act x g)) ∧
        (∀ x, psi (QAlgorithms.Papers.Independent.Intakethird100.P93.orbitClass B.right C.t.ker x) =
          B.psi x) ∧
        (∀ q k, psi (R.act q k) = psi q * QuotientGroup.kerLift C.t k) :=
  QAlgorithms.Papers.Independent.Intakethird100.P93.lemma_2_9_aux C B
