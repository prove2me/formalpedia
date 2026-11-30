-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.nonempty_ext_proetaleFreeSheaf_bigEllAdicSheaf_addEquiv_ellAdicCohomology
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-27T08:38:29.090796+00:00
-- url     : https://prove2.me/submissions/61eca4a9-e87b-4338-bca0-0bdacbdb6cf2

import Mathlib
import Definitions.hex_95.hex_a9.Def_ProEtale_BigProetaleSite

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-!
# Big versus small pro-étale site for `ℓ`-adic cohomology

For a scheme `X`, `Extⁿ(ℤ[h_X]^sh, ℤ_ℓ)` on the big pro-étale site is `Hⁿ(X_proét, ℤ_ℓ)`.
Let `G : X_proét ⥤ Sch` be the inclusion and `R = G^*` the restriction of sheaves, with left
adjoint `L = G^♯` (sheaf pullback). Then
* `R` is exact, since `G` is continuous and cocontinuous;
* `L` is left exact, since it factors through `Over X`: left Kan extension along
  `X_proét ⥤ Over X` is exact because that functor is representably flat, and along
  `Over.forget X` because each comma category has the final discrete subcategory
  `Discrete (U ⟶ X)`. Hence `R` preserves injectives;
* for such an adjunction, `Extⁿ(L A, F) ≅ Extⁿ(A, R F)` (`X4.extAdj_bijective`);
* `L` sends the free sheaf on the terminal object (the constant sheaf `ℤ`) to `ℤ[h_X]^sh`, and
  `R` sends the big `ℓ`-adic sheaf to the small one.

`X4.lanEvaluationIsoColim` and the `Free` section are adapted from C. Merten's pro-étale
project (Apache 2.0): `CategoryTheory.Functor.lanEvaluationIsoColim'`,
`Topology/Comparison/FreeSheaf.lean` and `Mathlib/CategoryTheory/Sites/SheafCohomology/
FreeAbelianSheaf.lean`. The proof of `X4.extAdj_bijective` follows Mathlib's
`Functor.mapExt_bijective_of_preservesInjectiveObjects`.
-/

universe u v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace X4
section ExtAdj

universe w v v' uC uD

open Abelian


variable {C : Type uC} [Category.{v} C] [Abelian C] {D : Type uD} [Category.{v'} D] [Abelian D]
  [HasExt.{w} C] [HasExt.{w} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- The comparison `Extⁿ(L A, F) → Extⁿ(A, R F)`: apply `R`, then precompose with the unit. -/
noncomputable def extAdj (A : C) (F : D) (n : ℕ) : Ext (L.obj A) F n →+ Ext A (R.obj F) n where
  toFun x := (Ext.mk₀ (adj.unit.app A)).comp (x.mapExactFunctor R) (zero_add n)
  map_zero' := by simp [Ext.mapExactFunctor_zero]
  map_add' x y := by simp [Ext.mapExactFunctor_add, Ext.comp_add]

lemma extAdj_apply (A : C) (F : D) (n : ℕ) (x : Ext (L.obj A) F n) :
    extAdj adj A F n x = (Ext.mk₀ (adj.unit.app A)).comp (x.mapExactFunctor R) (zero_add n) :=
  rfl

lemma extAdj_comp (A : C) {F F' : D} {n m p : ℕ} (x : Ext (L.obj A) F n) (y : Ext F F' m)
    (h : n + m = p) :
    extAdj adj A F' p (x.comp y h) = (extAdj adj A F n x).comp (y.mapExactFunctor R) h := by
  simp only [extAdj_apply, Ext.mapExactFunctor_comp]
  rw [Ext.comp_assoc _ _ _ (zero_add n) h (by omega)]

attribute [local instance] Ext.subsingleton_of_injective in
lemma extAdj_bijective [EnoughInjectives D] [R.PreservesInjectiveObjects] (A : C) (F : D)
    (n : ℕ) : Function.Bijective (extAdj adj A F n) := by
  induction n generalizing F with
  | zero =>
    have h : ⇑(extAdj adj A F 0) = (Ext.homEquiv₀.symm ∘ adj.homEquiv _ _ ∘ Ext.homEquiv₀) := by
      funext x
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      simp [extAdj_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.homEquiv₀,
        Adjunction.homEquiv_unit]
    rw [h]
    exact Ext.homEquiv₀.symm.bijective.comp ((adj.homEquiv _ _).bijective.comp
      Ext.homEquiv₀.bijective)
  | succ n hn =>
    let I : InjectivePresentation F := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have : Injective (S.map R).X₂ := Functor.PreservesInjectiveObjects.injective_obj I.injective
    have : Injective S.X₂ := I.injective
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have hS' : (S.map R).ShortExact := hS.map_of_exact R
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (extAdj adj A S.X₂ n) (extAdj adj A S.X₃ n) (extAdj adj A S.X₁ (n + 1))
      (by ext x; simp [extAdj_comp, Ext.mapExactFunctor_mk₀]; try rfl)
      (by ext x; simp [extAdj_comp, Ext.mapExactFunctor_extClass]; try rfl)
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' _ hS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' _ hS' n (n + 1) rfl))
      (hn _).surjective (hn _)
      (fun x₁ ↦ Ext.covariant_sequence_exact₁ _ hS x₁ (by subsingleton) rfl)
      (fun y₁ ↦ Ext.covariant_sequence_exact₁ _ hS' y₁ (by subsingleton) rfl)


end ExtAdj


section LanEvaluation

variable {C : Type u₂} [Category.{v₂} C] {D : Type u₃} [Category.{v₃} D]
  {E : Type u₁} [Category.{v₁} E]

/-- Pointwise formula for left Kan extensions without smallness assumptions (after
`CategoryTheory.Functor.lanEvaluationIsoColim'` in C. Merten's pro-étale project, Apache 2.0). -/
noncomputable def lanEvaluationIsoColim (F : C ⥤ D) (X : D)
    [∀ G : C ⥤ E, F.HasPointwiseLeftKanExtension G]
    [HasColimitsOfShape (CostructuredArrow F X) E] :
    F.lan ⋙ (evaluation D E).obj X ≅
      (Functor.whiskeringLeft _ _ E).obj (CostructuredArrow.proj F X) ⋙ colim :=
  NatIso.ofComponents (fun G ↦
    IsColimit.coconePointUniqueUpToIso
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X)
      (colimit.isColimit _)) (fun {G₁ G₂} φ ↦ by
    apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G₁ X).hom_ext
    intro T
    have h₁ := fun (G : C ⥤ E) ↦ IsColimit.comp_coconePointUniqueUpToIso_hom
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X) (colimit.isColimit _) T
    have h₂ := congr_app (F.lanUnit.naturality φ) T.left
    dsimp at h₁ h₂ ⊢
    simp only [Category.assoc] at h₁ ⊢
    simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
    rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
      ι_colimMap, Functor.whiskerLeft_app]
    rfl)

/-- If colimits over all the comma categories are exact, left Kan extension is exact. -/
lemma preservesFiniteLimits_lan (F : C ⥤ D)
    [∀ G : C ⥤ E, F.HasPointwiseLeftKanExtension G]
    [∀ X, HasColimitsOfShape (CostructuredArrow F X) E] [HasFiniteLimits E]
    [∀ X, HasExactColimitsOfShape (CostructuredArrow F X) E] :
    PreservesFiniteLimits (F.lan : (C ⥤ E) ⥤ D ⥤ E) := by
  constructor
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation
  intro X
  exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColim F X).symm

end LanEvaluation

section OverForget

variable {C : Type u₁} [Category.{v₁} C] (X U : C)

/-- The objects `(U, a)` of the comma category of `(Over.forget X).op` over `U`. -/
@[simps!]
def overDiscrete : Discrete (U ⟶ X) ⥤ CostructuredArrow (Over.forget X).op (op U) :=
  Discrete.functor fun a ↦ CostructuredArrow.mk (Y := op (Over.mk a)) (𝟙 (op U))

lemma overDiscrete_map_left_left {a b : Discrete (U ⟶ X)} (h : a ⟶ b) :
    ((overDiscrete X U).map h).left.unop.left = 𝟙 U := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨⟨rfl : a = b⟩⟩ := h
  rfl

/-- Its left adjoint, sending `(V, f : U ⟶ V)` to `f ≫ V.hom`. -/
@[simps]
def overDiscreteRetract : CostructuredArrow (Over.forget X).op (op U) ⥤ Discrete (U ⟶ X) where
  obj c := ⟨c.hom.unop ≫ c.left.unop.hom⟩
  map {c c'} f := eqToHom (by
    have h := congrArg Quiver.Hom.unop (CostructuredArrow.w f)
    have h' := Over.w f.left.unop
    ext
    dsimp at h h' ⊢
    rw [← h, Category.assoc, h'])

/-- `overDiscreteRetract ⊣ overDiscrete`. -/
def overDiscreteAdj : overDiscreteRetract X U ⊣ overDiscrete X U :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app c := CostructuredArrow.homMk (Over.homMk c.hom.unop rfl).op (by
            apply Quiver.Hom.unop_inj; simp)
          naturality := by
            intro c c' f
            have h := congrArg Quiver.Hom.unop (CostructuredArrow.w f)
            ext
            apply Quiver.Hom.unop_inj
            ext
            simp only [Functor.id_obj, Functor.comp_obj, CostructuredArrow.comp_left,
              Functor.id_map, Functor.comp_map, unop_comp, Over.comp_left,
              overDiscrete_map_left_left, Category.comp_id]
            simpa using h }
      counit := { app a := eqToHom (by ext; simp) }
      left_triangle := by ext; rfl
      right_triangle := by
        ext a
        apply Quiver.Hom.unop_inj
        ext
        simp only [Functor.comp_obj, Functor.id_obj, NatTrans.comp_app, Functor.whiskerLeft_app,
          Functor.whiskerRight_app, CostructuredArrow.comp_left, unop_comp, Over.comp_left,
          overDiscrete_map_left_left]
        simp [Functor.associator] }

instance : (overDiscrete X U).Final := Functor.final_of_adjunction (overDiscreteAdj X U)

end OverForget


section Schemes

variable (X : Scheme.{u})

/-- The inclusion of the small pro-étale site of `X` into the big site. -/
abbrev G : X.ProEt ⥤ Scheme.{u} := Scheme.ProEt.forget X ⋙ Over.forget X

abbrev JS : GrothendieckTopology X.ProEt := Scheme.ProEt.topology X
abbrev JO : GrothendieckTopology (Over X) := Scheme.proetaleTopology.over X
abbrev JB : GrothendieckTopology Scheme.{u} := Scheme.proetaleTopology

instance (U : Scheme.{u}) : HasExactColimitsOfShape (Discrete (U ⟶ X)) AddCommGrpCat.{u + 1} :=
  HasExactColimitsOfShape.of_domain_equivalence _
    (Discrete.equivalence Equiv.ulift : Discrete (ULift.{u + 1} (U ⟶ X)) ≌ _)

instance (V : Scheme.{u}ᵒᵖ) :
    HasExactColimitsOfShape (CostructuredArrow (Over.forget X).op V) AddCommGrpCat.{u + 1} :=
  hasExactColimitsOfShape_of_final _ (overDiscrete X V.unop)

instance : PreservesFiniteLimits ((Over.forget X).op.lan :
    ((Over X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ⥤ Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :=
  preservesFiniteLimits_lan _

instance (V : (Over X)ᵒᵖ) : IsFiltered (CostructuredArrow (Scheme.ProEt.forget X).op V) :=
  IsFiltered.of_equivalence (structuredArrowOpEquivalence (Scheme.ProEt.forget X) (unop V))

instance : HasFilteredColimitsOfSize.{u, u + 1} AddCommGrpCat.{u + 1} :=
  hasFilteredColimitsOfSize_of_univLE.{u, u + 1, u + 1, u + 1}

instance : AB5OfSize.{u, u + 1} AddCommGrpCat.{u + 1} :=
  AB5OfSize_of_univLE.{u, u + 1, u + 1, u + 1} AddCommGrpCat.{u + 1}

instance (V : (Over X)ᵒᵖ) : HasExactColimitsOfShape (CostructuredArrow (Scheme.ProEt.forget X).op V)
    AddCommGrpCat.{u + 1} :=
  AB5OfSize.ofShape _

instance : PreservesFiniteLimits ((Scheme.ProEt.forget X).op.lan :
    (X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ⥤ (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :=
  preservesFiniteLimits_lan _

instance : PreservesFiniteLimits
    ((Scheme.ProEt.forget X).sheafPullback AddCommGrpCat.{u + 1} (JS X) (JO X)) :=
  Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _

instance : PreservesFiniteLimits
    ((Over.forget X).sheafPullback AddCommGrpCat.{u + 1} (JO X) (JB)) := by
  have : PreservesFiniteLimits ((Over.forget X).op.lan ⋙ presheafToSheaf JB AddCommGrpCat.{u + 1}) :=
    comp_preservesFiniteLimits _ _
  have : PreservesFiniteLimits
      (Functor.sheafPullbackConstruction.sheafPullback (Over.forget X) AddCommGrpCat.{u + 1}
        (JO X) JB) :=
    comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso
    (Functor.sheafPullbackConstruction.sheafPullbackIso _ _ _ _).symm

/-- The restriction from the big site to the small site. -/
abbrev R : Sheaf JB AddCommGrpCat.{u + 1} ⥤ Sheaf (JS X) AddCommGrpCat.{u + 1} :=
  (G X).sheafPushforwardContinuous AddCommGrpCat.{u + 1} (JS X) JB

instance : (R X).PreservesInjectiveObjects := by
  have h2 := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((Over.forget X).sheafAdjunctionContinuous AddCommGrpCat.{u + 1} (JO X) JB)
  have h1 := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((Scheme.ProEt.forget X).sheafAdjunctionContinuous AddCommGrpCat.{u + 1} (JS X) (JO X))
  exact ⟨fun {I} hI ↦ h1.injective_obj (h2.injective_obj hI)⟩

lemma topology_eq_restrictedTopology :
    JS X = (Scheme.ProEt.forget X).restrictedTopology (JO X) :=
  MorphismProperty.toGrothendieck_comap_forget_eq_restrictedTopology _
    Scheme.proetalePrecoverage_le_precoverage_weaklyEtale

instance : (Scheme.ProEt.forget X).IsCocontinuous (JS X) (JO X) := by
  rw [topology_eq_restrictedTopology]
  infer_instance

instance : (G X).IsCocontinuous (JS X) JB :=
  isCocontinuous_comp (Scheme.ProEt.forget X) (Over.forget X) (JS X) (JO X) (L := JB)

instance : (R X).Additive := Functor.additive_of_preserves_binary_products _

lemma epi_R_map {F₁ F₂ : Sheaf JB AddCommGrpCat.{u + 1}} (f : F₁ ⟶ F₂) [Epi f] :
    Epi ((R X).map f) := by
  rw [← Sheaf.isLocallySurjective_iff_epi'] at *
  exact Presheaf.isLocallySurjective_whisker (JS X) JB (G X) f.hom

instance : PreservesFiniteColimits (R X) := by
  refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi (R X)).mpr ?_
  intro S hS
  refine ⟨?_, ?_⟩
  · exact ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono (R X)).mp
      inferInstance S hS).1
  · have := hS.epi_g
    exact epi_R_map X S.g

end Schemes


section Free

/-! Free abelian sheaves and their pullbacks, after `Topology.Comparison.FreeSheaf` and
`Mathlib.CategoryTheory.Sites.SheafCohomology.FreeAbelianSheaf` in C. Merten's pro-étale
project (Apache 2.0). -/

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]

/-- The free abelian sheaf functor `U ↦ (ℤ[h_U])^sh`. -/
noncomputable def freeSheaf (J : GrothendieckTopology C) [HasWeakSheafify J AddCommGrpCat.{u + 1}] :
    C ⥤ Sheaf J AddCommGrpCat.{u + 1} :=
  uliftYoneda.{u + 1} ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf J _

variable (F : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [F.IsContinuous J K]

/-- Sheafifying then pulling back is left Kan extending then sheafifying. -/
noncomputable def presheafToSheafCompSheafPullbackIso (A : Type*) [Category A]
    [HasWeakSheafify J A] [HasWeakSheafify K A] [∀ P : Cᵒᵖ ⥤ A, F.op.HasLeftKanExtension P]
    [(F.sheafPushforwardContinuous A J K).IsRightAdjoint] :
    presheafToSheaf J A ⋙ F.sheafPullback A J K ≅ F.op.lan ⋙ presheafToSheaf K A :=
  ((conjugateIsoEquiv
      ((sheafificationAdjunction J A).comp (F.sheafAdjunctionContinuous A J K))
      ((F.op.lanAdjunction A).comp (sheafificationAdjunction K A))).symm
    (NatIso.ofComponents fun _ ↦ Iso.refl _)).symm

variable [∀ P : Cᵒᵖ ⥤ Type (u + 1), F.op.HasLeftKanExtension P]
  [∀ P : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}, F.op.HasLeftKanExtension P]

/-- Free abelian presheaves commute with left Kan extension. -/
noncomputable def whiskeringFreeCompLanIso :
    (Functor.whiskeringRight Cᵒᵖ _ _).obj AddCommGrpCat.free.{u + 1} ⋙ F.op.lan ≅
      F.op.lan ⋙ (Functor.whiskeringRight Dᵒᵖ _ _).obj AddCommGrpCat.free.{u + 1} :=
  ((conjugateIsoEquiv
      ((Adjunction.whiskerRight Cᵒᵖ AddCommGrpCat.adj).comp (F.op.lanAdjunction _))
      ((F.op.lanAdjunction _).comp (Adjunction.whiskerRight Dᵒᵖ AddCommGrpCat.adj))).symm
    (NatIso.ofComponents fun _ ↦ Iso.refl _)).symm

variable [HasWeakSheafify J AddCommGrpCat.{u + 1}] [HasWeakSheafify K AddCommGrpCat.{u + 1}]
  [(F.sheafPushforwardContinuous AddCommGrpCat.{u + 1} J K).IsRightAdjoint]

/-- Pulling back the free abelian sheaf on `U` gives the free abelian sheaf on `F U`. -/
noncomputable def freeSheafCompSheafPullbackIso :
    freeSheaf J ⋙ F.sheafPullback AddCommGrpCat.{u + 1} J K ≅ F ⋙ freeSheaf K :=
  Functor.isoWhiskerLeft
      (uliftYoneda.{u + 1} ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free)
      (presheafToSheafCompSheafPullbackIso F J K _) ≪≫
    Functor.isoWhiskerLeft uliftYoneda.{u + 1}
      (Functor.isoWhiskerRight (whiskeringFreeCompLanIso F) (presheafToSheaf K _)) ≪≫
    Functor.isoWhiskerRight (Presheaf.compULiftYonedaIsoULiftYonedaCompLan.{u + 1} F).symm
      ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙ presheafToSheaf K _)

end Free

section Constant

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] {T : C} (hT : IsTerminal T)

lemma uniqueEquiv_map {A B : Type*} [Unique A] [Unique B] (f : A → B)
    (y : FreeAbelianGroup A) :
    FreeAbelianGroup.uniqueEquiv B (FreeAbelianGroup.map f y) =
      FreeAbelianGroup.uniqueEquiv A y := by
  induction y using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x => simp [FreeAbelianGroup.uniqueEquiv]
  | neg x h => simp [FreeAbelianGroup.uniqueEquiv]
  | add x y hx hy => simp [hx, hy]

/-- The free abelian presheaf on a terminal object is the constant presheaf `ℤ`. -/
noncomputable def freePresheafTerminalIso :
    uliftYoneda.{u + 1}.obj T ⋙ AddCommGrpCat.free ≅
      (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) :=
  letI (V : Cᵒᵖ) : Unique (ULift.{u + 1} (unop V ⟶ T)) :=
    ⟨⟨⟨hT.from _⟩⟩, fun f ↦ ULift.ext _ _ (hT.hom_ext _ _)⟩
  NatIso.ofComponents
    (fun V ↦ ((FreeAbelianGroup.uniqueEquiv _).trans AddEquiv.ulift.symm).toAddCommGrpIso)
    (fun {V V'} g ↦ by
      ext y
      apply AddEquiv.ulift.injective
      simp only [Functor.comp_obj, Functor.const_obj_obj, Functor.comp_map,
        Functor.const_obj_map, Category.comp_id]
      exact uniqueEquiv_map _ y)

/-- The constant sheaf `ℤ` is the free abelian sheaf on a terminal object. -/
noncomputable def constantSheafIsoFreeSheaf :
    (constantSheaf J AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ≅
      (freeSheaf J).obj T :=
  (presheafToSheaf J _).mapIso (freePresheafTerminalIso hT).symm

end Constant


section Final

universe w

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]

/-- Precomposition with an isomorphism. -/
noncomputable def precompAddEquiv {A A' : C} (e : A ≅ A') (Y : C) (n : ℕ) :
    Abelian.Ext.{w} A' Y n ≃+ Abelian.Ext.{w} A Y n where
  toFun x := (Abelian.Ext.mk₀ e.hom).comp x (zero_add n)
  invFun x := (Abelian.Ext.mk₀ e.inv).comp x (zero_add n)
  left_inv x := by simp [Abelian.Ext.mk₀_comp_mk₀_assoc]
  right_inv x := by simp [Abelian.Ext.mk₀_comp_mk₀_assoc]
  map_add' x y := by simp [Abelian.Ext.comp_add]

end Final

end X4

open X4 in
theorem solution (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Nonempty (Abelian.Ext.{u + 1} (Scheme.proetaleFreeSheaf X) (Scheme.bigEllAdicSheaf.{u} ℓ) n ≃+
      X.EllAdicCohomology ℓ n) := by
  let T : X.ProEt := MorphismProperty.Over.mk ⊤ (𝟙 X) (MorphismProperty.id_mem _ X)
  have hT : IsTerminal T := MorphismProperty.Over.mkIdTerminal _ _
  let adj := (G X).sheafAdjunctionContinuous AddCommGrpCat.{u + 1} (JS X) JB
  let e₀ : ((G X).sheafPullback AddCommGrpCat.{u + 1} (JS X) JB).obj ((freeSheaf (JS X)).obj T) ≅
      Scheme.proetaleFreeSheaf X :=
    (freeSheafCompSheafPullbackIso (G X) (JS X) JB).app T
  let e₁ := constantSheafIsoFreeSheaf (JS X) hT
  exact ⟨(precompAddEquiv e₀ _ n).trans
    ((AddEquiv.ofBijective _ (extAdj_bijective adj _ (Scheme.bigEllAdicSheaf.{u} ℓ) n)).trans
      (precompAddEquiv e₁ _ n))⟩
