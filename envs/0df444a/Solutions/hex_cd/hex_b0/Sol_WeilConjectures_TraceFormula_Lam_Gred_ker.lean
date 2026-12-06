-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Lam.Gred_ker
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T18:04:48.230072+00:00
-- url     : https://prove2.me/submissions/e874517b-35fd-4819-a394-42838f0a4385

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_2b.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotient
import Definitions.hex_80.hex_57.Def_WeilConjectures_CurveTrace_PerfectGodementQuotientColimits
import Definitions.hex_69.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotientExact
import Definitions.hex_49.hex_d3.Def_WeilConjectures_CurveTrace_PerfectGodementSectionInjective
import Definitions.hex_5c.hex_f8.Def_WeilConjectures_CurveTrace_PerfectGodementSectionsColimits
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_8d.hex_ce.Def_WeilConjectures_CurveTrace_PerfectSectionsEvaluation
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_b1.hex_7e.Def_WeilConjectures_TraceFormula_CorollaryLamExact
import Definitions.hex_6b.hex_fd.Def_WeilConjectures_TraceFormula_CorollaryLamGodement
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Lam.Gred_ker`

P. Deligne, SGA 4 1/2, Rapport sur la formule des traces, 4.12 (b) and (c): the cohomology complexes are replaced by complexes with flat components, compatible with extension of scalars, by means of the Godement resolution, pp. 97-98 (PDF pp. 102-103); SGA 4, tome 3 (reedition), Exposé XVII, 4.2.10. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0})

variable (S : ShortComplex (SmallEtaleAbelianSheaf X))

variable (hS : S.ShortExact)

/-- All columns start with monomorphisms, so the snake boundary has zero source. -/
theorem quotientSnake_zero_kernel : IsZero (quotientSnakeInput X S hS).L₀.X₃ := by
  let T := quotientSnakeInput X S hS
  have : Mono T.v₁₂.τ₃ := inferInstanceAs (Mono ((unit X).app S.X₃))
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_mono T.v₀₁.τ₃).1
  simp only [Category.id_comp, zero_comp]
  apply (cancel_mono T.v₁₂.τ₃).1
  have hw := congrArg (fun a : T.L₀ ⟶ T.L₂ => a.τ₃) T.w₀₂
  simpa only [ShortComplex.comp_τ₃, ShortComplex.zero_τ₃, zero_comp] using hw

include hS in
/-- The actual quotient maps short exact coefficient sequences to short exact sequences. -/
theorem quotient_shortExact : (S.map (quotient X)).ShortExact := by
  let T := quotientSnakeInput X S hS
  have hδ : T.δ = 0 := (quotientSnake_zero_kernel X S hS).eq_of_src _ _
  have hm : Mono T.L₃.f := (T.L₂'.exact_iff_mono hδ).1 T.L₂'_exact
  have : Epi T.L₂.g := (hS.map_of_exact (step X)).epi_g
  have he : Epi T.L₃.g := inferInstance
  exact ShortComplex.ShortExact.mk' T.L₃_exact hm he

instance quotient_preservesFiniteLimits : PreservesFiniteLimits (quotient X) := by
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono (quotient X)).2
  intro S hS
  exact ⟨(quotient_shortExact X S hS).exact, (quotient_shortExact X S hS).mono_f⟩

instance quotientIter_preservesFiniteLimits (q : ℕ) : PreservesFiniteLimits (quotientIter X q) := by
  induction q with
  | zero => change PreservesFiniteLimits (𝟭 _); infer_instance
  | succ q ih =>
    have := ih
    change PreservesFiniteLimits (quotientIter X q ⋙ quotient X)
    exact comp_preservesFiniteLimits _ _

end WeilConjectures.CurveTrace.Godement

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0})

instance globalSections_preservesFiniteLimits :
    PreservesFiniteLimits (CompactSupportModel.sectionsFunctor (X := X)) := by
  exact preservesFiniteLimits_of_natIso (sectionsEvaluationIso X).symm

instance normalizedTermSections_preservesFiniteLimits (q : ℕ) :
    PreservesFiniteLimits (Normalized.termFunctor X q ⋙ CompactSupportModel.sectionsFunctor) := by
  change PreservesFiniteLimits (quotientIter X q ⋙ (step X ⋙ CompactSupportModel.sectionsFunctor))
  exact comp_preservesFiniteLimits _ _

end WeilConjectures.CurveTrace.Godement

noncomputable section

namespace WeilConjectures.TraceFormula.Lam

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.TraceFormula.Model

set_option backward.isDefEq.respectTransparency.types false

section ExactFunctor

variable (E : Ab.{1} ⥤ Ab.{1}) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]

lemma exact_map {A B C : Ab.{1}} (u : A ⟶ B) (v : B ⟶ C) (h : u ≫ v = 0)
    (hex : Function.Exact u v) : Function.Exact (E.map u) (E.map v) := by
  let S := ShortComplex.mk u v h
  have hS : S.Exact := S.ab_exact_iff_function_exact.mpr hex
  exact (S.map E).ab_exact_iff_function_exact.mp (hS.map E)

omit [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
lemma map_nsmul_apply {A : Ab.{1}} (k : ℕ) (x : E.obj A) : E.map (k • 𝟙 A) x = k • x := by
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

end ExactFunctor

section ZModSeq

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma zmod_red_exact {j ν : ℕ} (h : j ≤ ν) (x : ZMod (ℓ ^ (ν + 1))) :
    ZMod.castHom (pow_dvd_pow ℓ (Nat.add_le_add_right h 1)) (ZMod (ℓ ^ (j + 1))) x = 0 ↔
      ∃ y : ZMod (ℓ ^ (ν + 1)), (ℓ ^ (j + 1)) • y = x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ (ν + 1))), smul_eq_mul, ← Nat.cast_mul, ← hk,
      ZMod.natCast_zmod_val]
  · rintro ⟨y, rfl⟩
    rw [← ZMod.natCast_zmod_val y, ← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ (ν + 1))), smul_eq_mul,
      ← Nat.cast_mul, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (pow_dvd_pow ℓ (Nat.add_le_add_right h 1))).mpr (dvd_mul_right _ _)

end ZModSeq

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0})

instance instPreservesFiniteLimitsAbEq (q : ℕ) : PreservesFiniteLimits (Eq X q) := by
  dsimp only [Eq]
  infer_instance

instance instPreservesFiniteColimitsAbEq (q : ℕ) : PreservesFiniteColimits (Eq X q) := by
  dsimp only [Eq]
  infer_instance

instance instAdditiveAbEq (q : ℕ) : (Eq X q).Additive := by
  dsimp only [Eq]
  infer_instance

lemma ψ_natural_hom {j ν : ℕ} (h : j ≤ ν) (q : ℕ) :
    (GredMap ℓ X h).f (q : ℤ) ≫ (ψ ℓ X j q).hom = (ψ ℓ X ν q).hom ≫ (Eq X q).map (redLamG ℓ h) := by
  change CurveTrace.CompactSupportModel.sectionsFunctor.map ((HomologicalComplex.extendMap
      ((CurveTrace.Godement.Normalized.complexFunctor X).map
        ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map (redLamG ℓ h)))
      ComplexShape.embeddingUpNat).f (q : ℤ)) ≫
    CurveTrace.CompactSupportModel.sectionsFunctor.map
      ((CurveTrace.Godement.Normalized.complex X (const X (Lam.{0} ℓ j))).extendXIso
        ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl).hom = _
  rw [← Functor.map_comp, HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat
    (i := q) (i' := (q : ℤ)) rfl, Category.assoc, Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id, Functor.map_comp]
  rfl

lemma ψe_natural {j ν : ℕ} (h : j ≤ ν) (q : ℕ) (x : (GLz ℓ X ν).X q) :
    ψe ℓ X j q (Gred ℓ X h q x) = (Eq X q).map (redLamG ℓ h) (ψe ℓ X ν q x) :=
  congrArg (fun F ↦ F.hom x) (ψ_natural_hom ℓ X h q)

lemma ψe_nsmul (ν q k : ℕ) (x : (GLz ℓ X ν).X q) :
    ψe ℓ X ν q (k • x) = (Eq X q).map (k • 𝟙 _) (ψe ℓ X ν q x) := by
  rw [map_nsmul, map_nsmul_apply]

omit [Fact ℓ.Prime] in
lemma pow_smul_eq_nsmul {ν : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod (ℓ ^ (ν + 1))) M]
    (j : ℕ) (x : M) : ((ℓ : ZMod (ℓ ^ (ν + 1))) ^ j) • x = (ℓ ^ j) • x := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

/-- Transport d'une exactitude de `E_q`. -/
lemma ex_transport {ν : ℕ} (q : ℕ) {k : ℕ} {u : Lam.{0} ℓ ν ⟶ Lam.{0} ℓ ν}
    (hu : u = k • 𝟙 _) {j' : ℕ} {M' : Type*} [AddCommGroup M'] (g : (GLz ℓ X ν).X q →+ M')
    (w : Lam.{0} ℓ ν ⟶ Lam.{0} ℓ j') (eM : M' ≃+ (Eq X q).obj (Lam.{0} ℓ j'))
    (hg : ∀ x, eM (g x) = (Eq X q).map w (ψe ℓ X ν q x))
    (hex : Function.Exact ((Eq X q).map u) ((Eq X q).map w)) (x : (GLz ℓ X ν).X q)
    (hx : g x = 0) : ∃ y : (GLz ℓ X ν).X q, x = k • y := by
  obtain ⟨y, hy⟩ := (hex (ψe ℓ X ν q x)).mp (by rw [← hg, hx, map_zero])
  refine ⟨(ψe ℓ X ν q).symm y, (ψe ℓ X ν q).injective ?_⟩
  rw [ψe_nsmul, AddEquiv.apply_symm_apply, ← hy, hu]

/-- The kernel of the reduction of Godement terms `Λ_ν → Λ_j` consists of the multiples of `ℓ^{j+1}`. -/
theorem _root_.solution {j ν : ℕ} (h : j ≤ ν) (q : ℕ) (x : (GLz ℓ X ν).X q)
    (hx : Gred ℓ X h q x = 0) :
    ∃ y : (GLz ℓ X ν).X q, x = ((ℓ : ZMod (ℓ ^ (ν + 1))) ^ (j + 1)) • y := by
  have hex := exact_map (Eq X q) ((ℓ ^ (j + 1)) • 𝟙 (Lam.{0} ℓ ν)) (redLamG ℓ h)
    (by
      ext ⟨a⟩
      apply ULift.ext
      change ZMod.castHom (pow_dvd_pow ℓ (Nat.add_le_add_right h 1)) (ZMod (ℓ ^ (j + 1)))
        ((ℓ ^ (j + 1)) • a) = 0
      exact (zmod_red_exact ℓ h _).mpr ⟨a, rfl⟩)
    (fun y ↦ by
      obtain ⟨a⟩ := y
      constructor
      · intro ha
        have ha' : ZMod.castHom (pow_dvd_pow ℓ (Nat.add_le_add_right h 1))
            (ZMod (ℓ ^ (j + 1))) a = 0 := congrArg ULift.down ha
        obtain ⟨b, rfl⟩ := (zmod_red_exact ℓ h a).mp ha'
        exact ⟨⟨b⟩, rfl⟩
      · rintro ⟨⟨b⟩, hb⟩
        have hb' : (ℓ ^ (j + 1)) • b = a := congrArg ULift.down hb
        exact ULift.ext _ _ ((zmod_red_exact ℓ h a).mpr ⟨b, hb'⟩))
  simp_rw [pow_smul_eq_nsmul]
  exact ex_transport ℓ X q rfl (Gred ℓ X h q).toAddMonoidHom (redLamG ℓ h) (ψe ℓ X j q)
    (fun x ↦ ψe_natural ℓ X h q x) hex x hx

end WeilConjectures.TraceFormula.Lam
