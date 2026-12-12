-- Prove2me | solution 1 for GlobalTheory.SpreadTorMatch.torMatch_of_spread
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T20:56:21.808531+00:00
-- url     : https://prove2.me/submissions/3bce765a-2b31-40e6-8c5b-adb731f38218

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_8f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqTorusOfClassify
import Definitions.hex_96.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothCommGroupSchemeEqOfPowEqOfClosedPoint
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricTorsionUniformisationEqRestrictCharacters
import Definitions.hex_69.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricTorsionSectionEqPulledTraitPointField
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_c0.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowCompOfIsMonHom
import Theorems.hex_60.hex_c5.Thm_GlobalTheory_LocalRigid_eq_of_pow_eq_of_closedPoint
import Theorems.hex_03.hex_a4.Thm_GlobalTheory_ToricTorsionCompare_units_of_pow_eq_one
import Theorems.hex_c8.hex_bd.Thm_GlobalTheory_LiePull_exists_pushEquiv
import Theorems.hex_91.hex_4c.Thm_GlobalTheory_ToricOverField_exists_point
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_ToricOverField_unitOn_val_map
import Theorems.hex_60.hex_26.Thm_GlobalTheory_SplitTorus_charUnit_val
import Theorems.hex_bd.hex_de.Thm_GlobalTheory_SplitTorus_isGrpPullback_bcMap
import Theorems.hex_48.hex_6c.Thm_GlobalTheory_SplitTorus_torusMap_appTop_chi

import Theorems.hex_c6.hex_9a.Thm_GlobalTheory_ToricTorsionUnif_exists_torsion_toG
import Theorems.hex_3e.hex_5b.Thm_GlobalTheory_ToricTorsionUnif_generic
import Theorems.hex_0f.hex_31.Thm_GlobalTheory_ToricTorsionSec_spMap_comp
import Theorems.hex_e8.hex_c3.Thm_GlobalTheory_ToricTorsionSec_appTop_unitOn
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ToricTorsionSec_isPull_trans
import Theorems.hex_c5.hex_b9.Thm_GlobalTheory_ToricTorsionSec_isPullF_trans
import Theorems.hex_88.hex_f9.Thm_GlobalTheory_ToricTorsionSec_isPullF_torusPt
import Theorems.hex_aa.hex_4d.Thm_GlobalTheory_TorusTorsion_exists_torusPt
import Theorems.hex_b5.hex_10.Thm_GlobalTheory_TorusTorsion_exists_nsmul_zero
import Theorems.hex_3f.hex_e5.Thm_GlobalTheory_TorusTorsion_isPull_of_units
import Theorems.hex_89.hex_f1.Thm_GlobalTheory_TorsionImage_qkToAkU_unique
import Theorems.hex_83.hex_03.Thm_GlobalTheory_TorusPart_gtTorus_left
import Theorems.hex_70.hex_ea.Thm_GlobalTheory_TorsionFormCompare_formalEq_iff
import Theorems.hex_ce.hex_a2.Thm_GlobalTheory_FormalPoint_hasCoords_iff
import Theorems.hex_f2.hex_6b.Thm_GlobalTheory_TorusTorsion_TorusVal_val_eq
import Theorems.hex_03.hex_f4.Thm_GlobalTheory_UnitValue_eSec_pullback_fst
import Theorems.hex_79.hex_2d.Thm_GlobalTheory_splitTorusPointsEquiv_val
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator

/-!
This proof is adapted from `PowCompOfIsMonHom.lean` and `EqTorusOfClassify.lean`
in `leanprover-community/riemann-hypothesis` at commit
`5767e99263c7588cccd69dfb9336ef71bfd41ee3`. The construction of toric torsion
sections is included below using proved platform lemmas.
-/

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.SpreadTorMatch

private theorem spMap_comp_ringHom' {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : spMap (g.comp f) = spMap g ≫ spMap f := by
  simp [spMap]

private theorem section_over_local : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G →
    ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (U : Unif (maximalIdeal R) D A G) (k : ℕ)
    (s : ∀ (B : Type) [CommRing B] (a : R →+* B) (τ : Multiplicative D.toPre.X →* Bˣ), τ ^ k = 1 → (Over.mk (spMap a) ⟶ G)),
    (∀ (B : Type) [CommRing B] (a : R →+* B) τ h, s B a τ h ^ k = 1) →
    (∀ (B B' : Type) [CommRing B] [CommRing B'] (a : R →+* B) (a' : R →+* B') (f : B →+* B') τ h τ' h',
      a' = f.comp a → (∀ χ, (τ' χ : B') = f (τ χ : B)) → (s B' a' τ' h').left = spMap f ≫ (s B a τ h).left) →
    (∀ (B B' : Type) [CommRing B] [CommRing B'] (a : R →+* B) (ha : ∀ x ∈ maximalIdeal R ^ (0 + 1), a x = 0) (a' : R →+* B') (f : B →+* B')
      (G₀ : Over (Sp B)) [GrpObj G₀] (m₀ : G₀.left ⟶ G.left) (hm₀ : IsGrpPullback G₀ G (spMap a) m₀) τ h
      (z : Over.mk (spMap f) ⟶ splitTorus (Sp B) D.toPre.X),
      a' = f.comp a → (∀ χ, GlobalTheory.UU.chV z χ = unitOn (τ (Multiplicative.ofAdd χ))) →
      (s B' a' τ h).left = (z ≫ GlobalTheory.TorusPart.gtTorus (U.gt 0) ha hm₀).left ≫ m₀) →
    ∀ (X' : Type) [AddCommGroup X'] (ρ : D.toPre.X →+ X')
      (V : Type) [CommRing V] [IsLocalRing V] (ψ : R →+* V) (GV : Over (Sp V)) [GrpObj GV] [IsCommMonObj GV]
      (mV : GV.left ⟶ G.left) (hmV : IsGrpPullback GV G (spMap ψ) mV)
      (j : splitTorus (Sp V) X' ⟶ GV) [IsMonHom j]
      (G₀ : Over (Sp (ResidueField V))) [GrpObj G₀] (m₀ : G₀.left ⟶ GV.left)
      (hm₀ : IsGrpPullback G₀ GV (spMap (residue V)) m₀)
      (h₀ : ∀ x ∈ maximalIdeal R ^ (0 + 1), (residue V).comp ψ x = 0) (m₀' : G₀.left ⟶ G.left)
      (hm₀' : IsGrpPullback G₀ G (spMap ((residue V).comp ψ)) m₀'),
      m₀' = m₀ ≫ mV →
      GlobalTheory.TorusPart.pullTorus hm₀ j = GlobalTheory.SplitTorus.torusMap _ ρ ≫ GlobalTheory.TorusPart.gtTorus (U.gt 0) h₀ hm₀' →
    ∀ (W : Type) [CommRing W] [IsLocalRing W] (u : V →+* W), IsLocalHom u → IsUnit (k : W) →
    ∀ (τW : Multiplicative X' →* Wˣ) (τ : Multiplicative D.toPre.X →* Wˣ) (h : τ ^ k = 1),
      τW ^ k = 1 → (∀ χ, τ (Multiplicative.ofAdd χ) = τW (Multiplicative.ofAdd (ρ χ))) →
    ∀ (z : Over.mk (spMap u) ⟶ splitTorus (Sp V) X'),
      (∀ χ, GlobalTheory.UU.chV z χ = unitOn (τW (Multiplicative.ofAdd χ))) →
      (s W (u.comp ψ) τ h).left = (z ≫ j).left ≫ mV := by
  intro R _ _ _ G _ _ hG D A U k s hpow hnat htor X' _ ρ V _ _ ψ GV _ _ mV hmV j _ G₀ _ m₀ hm₀ h₀ m₀' hm₀'
    hmm hpt W _ _ u hu hk τW τ h hτWk hτ z hz
  obtain ⟨_, hsm, _, _, _, _⟩ := hG
  obtain ⟨e, he⟩ := GlobalTheory.LiePull.exists_pushEquiv hmV (Over.mk (spMap u)) (spMap (u.comp ψ))
    (spMap_comp_ringHom' ψ u)

  have hzk : z ^ k = 1 := by
    apply (GlobalTheory.splitTorusPointsEquiv (Sp V) X' (Over.mk (spMap u))).injective
    rw [map_pow, map_one]
    refine MonoidHom.ext fun χ => ?_
    have h1 := hz (Multiplicative.toAdd χ)
    simp only [GlobalTheory.UU.chV, ofAdd_toAdd] at h1
    have h2 : τW χ ^ k = 1 := by simpa using DFunLike.congr_fun hτWk χ
    rw [MonoidHom.pow_apply, MonoidHom.one_apply, h1]
    simp only [unitOn, ← map_pow, h2, map_one]
  have hy : (e (z ≫ j)) ^ k = 1 := by
    rw [← map_pow, ← MonObj.pow_comp, hzk, MonObj.one_comp, map_one]
  suffices hxy : s W (u.comp ψ) τ h = e (z ≫ j) by
    rw [hxy, he]
  refine GlobalTheory.LocalRigid.eq_of_pow_eq_of_closedPoint (Sp R) G hsm W (spMap (u.comp ψ)) k hk _ _
    (by rw [hpow W (u.comp ψ) τ h, hy]) (ResidueField W) (residue W) inferInstance ?_

  let τκ : Multiplicative D.toPre.X →* (ResidueField W)ˣ := (Units.map (residue W).toMonoidHom).comp τ
  have h3 : ∀ χ, τ χ ^ k = 1 := fun χ => by simpa using DFunLike.congr_fun h χ
  have hκ : τκ ^ k = 1 := by
    refine MonoidHom.ext fun χ => ?_
    rw [MonoidHom.pow_apply, MonoidHom.one_apply]
    show (Units.map (residue W).toMonoidHom (τ χ)) ^ k = 1
    rw [← map_pow, h3, map_one]
  have hres : (ResidueField.map u).comp (residue V) = (residue W).comp u := ResidueField.map_comp_residue u
  have hb := GlobalTheory.SplitTorus.isGrpPullback_bcMap (spMap (residue V)) X'
  have hw : (spMap (residue W) ≫ z.left) ≫ (splitTorus (Sp V) X').hom =
      spMap (ResidueField.map u) ≫ spMap (residue V) := by
    rw [Category.assoc, Over.w z]
    show spMap (residue W) ≫ spMap u = _
    rw [← spMap_comp_ringHom', ← spMap_comp_ringHom', hres]
  let z₁ : Over.mk (spMap (ResidueField.map u)) ⟶ splitTorus (Sp (ResidueField V)) X' :=
    Over.homMk (hb.1.lift _ _ hw) (hb.1.lift_snd _ _ _)
  have key : z₁.left ≫ GlobalTheory.SplitTorus.bcMap (spMap (residue V)) X' = spMap (residue W) ≫ z.left :=
    hb.1.lift_fst _ _ _
  let z₀ := z₁ ≫ GlobalTheory.SplitTorus.torusMap (Sp (ResidueField V)) ρ
  have hz₀ : ∀ χ, GlobalTheory.UU.chV z₀ χ = unitOn (τκ (Multiplicative.ofAdd χ)) := by
    intro χ
    apply Units.ext
    have hτκ : ((τκ (Multiplicative.ofAdd χ) : (ResidueField W)ˣ) : ResidueField W) =
        residue W (τW (Multiplicative.ofAdd (ρ χ)) : W) := by
      show residue W (τ (Multiplicative.ofAdd χ) : W) = _
      rw [hτ]
    rw [GlobalTheory.UU.chV_val, GlobalTheory.ToricOverField.unitOn_val_map (residue W) _ _ hτκ, ← hz (ρ χ), GlobalTheory.UU.chV_val]
    have hk2 := congrArg (fun φ => φ.appTop.hom (charUnit (Sp V) X' (ρ χ)).val) key
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at hk2
    rw [← hk2, GlobalTheory.UU.bcMap_charUnit]
    simp only [z₀, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
      GlobalTheory.SplitTorus.charUnit_val, GlobalTheory.SplitTorus.torusMap_appTop_chi]
  have hfa : (residue W).comp (u.comp ψ) = (ResidueField.map u).comp ((residue V).comp ψ) := by
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, hres]
  have hT := htor (ResidueField V) (ResidueField W) ((residue V).comp ψ) h₀ ((residue W).comp (u.comp ψ))
    (ResidueField.map u) G₀ m₀' hm₀' τκ hκ z₀ hfa hz₀
  have hN := hnat W (ResidueField W) (u.comp ψ) ((residue W).comp (u.comp ψ)) (residue W) τ h τκ hκ rfl
    (fun χ => rfl)
  rw [← hN, hT, he]
  have hz0gt : z₀ ≫ GlobalTheory.TorusPart.gtTorus (U.gt 0) h₀ hm₀' = z₁ ≫ GlobalTheory.TorusPart.pullTorus hm₀ j := by
    show (z₁ ≫ _) ≫ _ = _
    rw [Category.assoc, ← hpt]
  rw [hz0gt, hmm]
  simp only [Over.comp_left, Category.assoc]
  rw [← Category.assoc (GlobalTheory.TorusPart.pullTorus hm₀ j).left, GlobalTheory.TorusPart.pullTorus_left, ← Category.assoc,
    ← Category.assoc, key]
  simp only [Category.assoc]

private theorem section_over_field : ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W] (G' : Over (Sp W)) [GrpObj G'] [IsCommMonObj G']
    (D' : DegData W (maximalIdeal W)) (A' : PolAV (Sp (FractionRing W))) (U' : Unif (maximalIdeal W) D' A' G') (k : ℕ)
    (s' : ∀ (B : Type) [CommRing B] (a : W →+* B) (τ : Multiplicative D'.toPre.X →* Bˣ), τ ^ k = 1 → (Over.mk (spMap a) ⟶ G')),
    (∀ (B B' : Type) [CommRing B] [CommRing B'] (a : W →+* B) (ha : ∀ x ∈ maximalIdeal W ^ (0 + 1), a x = 0) (a' : W →+* B') (f : B →+* B')
      (G₀ : Over (Sp B)) [GrpObj G₀] (m₀ : G₀.left ⟶ G'.left) (hm₀ : IsGrpPullback G₀ G' (spMap a) m₀) τ h
      (z : Over.mk (spMap f) ⟶ splitTorus (Sp B) D'.toPre.X),
      a' = f.comp a → (∀ χ, GlobalTheory.UU.chV z χ = unitOn (τ (Multiplicative.ofAdd χ))) →
      (s' B' a' τ h).left = (z ≫ GlobalTheory.TorusPart.gtTorus (U'.gt 0) ha hm₀).left ≫ m₀) →
    ∀ (R : Type) [CommRing R] (G : Over (Sp R)) (β : G'.left ⟶ G.left)
      (V : Type) [CommRing V] (G₁ : Over (Sp V)) [GrpObj G₁] (m₁ : G₁.left ⟶ G.left)
      (Ω : Type) [Field Ω] (α : V →+* Ω) (b : W →+* Ω) (hb : ∀ x ∈ maximalIdeal W ^ (0 + 1), b x = 0)
      (GΩ : Over (Sp Ω)) [GrpObj GΩ] (n : GΩ.left ⟶ G₁.left) (hn : IsGrpPullback GΩ G₁ (spMap α) n)
      (n' : GΩ.left ⟶ G'.left) (hn' : IsGrpPullback GΩ G' (spMap b) n')
      (j : splitTorus (Sp V) D'.toPre.X ⟶ G₁),
      GlobalTheory.TorusPart.pullTorus hn j = GlobalTheory.TorusPart.gtTorus (U'.gt 0) hb hn' →
      n ≫ m₁ = n' ≫ β →
    ∀ (Ω' : Type) [Field Ω'] (σ : Ω →+* Ω') (a' : W →+* Ω'), a' = σ.comp b →
    ∀ (Y : Type) [CommRing Y] (u : V →+* Y) (w : Y →+* Ω'), w.comp u = σ.comp α →
    ∀ (τY : Multiplicative D'.toPre.X →* Yˣ) (τ'' : Multiplicative D'.toPre.X →* Ω'ˣ) (h : τ'' ^ k = 1),
      (∀ χ, (τ'' χ : Ω') = w (τY χ : Y)) →
    ∀ (z : Over.mk (spMap u) ⟶ splitTorus (Sp V) D'.toPre.X),
      (∀ χ, GlobalTheory.UU.chV z χ = unitOn (τY (Multiplicative.ofAdd χ))) →
      (s' Ω' a' τ'' h).left ≫ β = spMap w ≫ (z ≫ j).left ≫ m₁ := by
  intro W _ _ _ G' _ _ D' A' U' k s' htor R _ G β V _ G₁ _ m₁ Ω _ α b hb GΩ _ n hn n' hn' j hpull hcomm
    Ω' _ σ a' ha' Y _ u w hwu τY τ'' h hτ z hz
  have hb2 := GlobalTheory.SplitTorus.isGrpPullback_bcMap (spMap α) D'.toPre.X
  have hw : (spMap w ≫ z.left) ≫ (splitTorus (Sp V) D'.toPre.X).hom = spMap σ ≫ spMap α := by
    rw [Category.assoc, Over.w z]
    show spMap w ≫ spMap u = _
    rw [← spMap_comp_ringHom', ← spMap_comp_ringHom', hwu]
  let z₀ : Over.mk (spMap σ) ⟶ splitTorus (Sp Ω) D'.toPre.X :=
    Over.homMk (hb2.1.lift _ _ hw) (hb2.1.lift_snd _ _ _)
  have key : z₀.left ≫ GlobalTheory.SplitTorus.bcMap (spMap α) D'.toPre.X = spMap w ≫ z.left :=
    hb2.1.lift_fst _ _ _
  have hz₀ : ∀ χ, GlobalTheory.UU.chV z₀ χ = unitOn (τ'' (Multiplicative.ofAdd χ)) := by
    intro χ
    apply Units.ext
    rw [GlobalTheory.UU.chV_val, GlobalTheory.ToricOverField.unitOn_val_map w _ _ (hτ _), ← hz χ, GlobalTheory.UU.chV_val]
    have hk2 := congrArg (fun φ => φ.appTop.hom (charUnit (Sp V) D'.toPre.X χ).val) key
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at hk2
    rw [← hk2, GlobalTheory.UU.bcMap_charUnit]
  have hT := htor Ω Ω' b hb a' σ GΩ n' hn' τ'' h z₀ ha' hz₀
  rw [hT, ← hpull]
  simp only [Over.comp_left, Category.assoc]
  rw [← hcomm, ← Category.assoc (GlobalTheory.TorusPart.pullTorus hn j).left, GlobalTheory.TorusPart.pullTorus_left,
    ← Category.assoc, ← Category.assoc, key]
  simp only [Category.assoc]

private theorem pow_eq_one_comp {L M N : Type} [Monoid L] [Monoid M] [CommMonoid N] (τ : M →* N) (ρ : L →* M)
    (k : ℕ) (h : τ ^ k = 1) : (τ.comp ρ) ^ k = 1 := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.pow_apply, MonoidHom.comp_apply, ← MonoidHom.pow_apply, h]
  simp only [MonoidHom.one_apply]

private theorem pow_eq_one_map {M N P : Type} [Monoid M] [CommMonoid N] [CommMonoid P] (f : N →* P) (τ : M →* N)
    (k : ℕ) (h : τ ^ k = 1) : (f.comp τ) ^ k = 1 := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.pow_apply, MonoidHom.comp_apply, ← map_pow, ← MonoidHom.pow_apply, h]
  simp only [MonoidHom.one_apply, map_one]

private theorem lift_torsion_units (K : Type) [Field K] (O : ValuationSubring K) (X : Type) [AddCommGroup X] (k : ℕ)
    (hk : 1 ≤ k) (τ : Multiplicative X →* Kˣ) (h : τ ^ k = 1) :
    ∃ τO : Multiplicative X →* Oˣ, τO ^ k = 1 ∧ (Units.map O.subtype.toMonoidHom).comp τO = τ := by
  obtain ⟨τO, hτO⟩ := GlobalTheory.ToricTorsionCompare.units_of_pow_eq_one K O X k hk τ h
  have e : (Units.map O.subtype.toMonoidHom).comp τO = τ := MonoidHom.ext fun x => Units.ext (hτO x)
  refine ⟨τO, MonoidHom.ext fun x => ?_, e⟩
  apply Units.map_injective (f := O.subtype.toMonoidHom) (fun a b hab => Subtype.ext hab)
  rw [MonoidHom.pow_apply, map_pow, ← MonoidHom.comp_apply, e, ← MonoidHom.pow_apply, h]
  simp only [MonoidHom.one_apply, map_one]

private theorem exists_local_valuation_lift (A : Type) [CommRing A] [IsLocalRing A] (K : Type) [Field K] (f : A →+* K) :
    ∃ (O : ValuationSubring K) (φ : A →+* O), IsLocalHom φ ∧ ∀ x, (φ x : K) = f x := by
  obtain ⟨O, hle, hloc⟩ := (LocalSubring.range f).exists_le_valuationSubring
  refine ⟨O, f.codRestrict O (fun x => hle (f.mem_range_self x)), ⟨fun x hx => ?_⟩, fun x => rfl⟩
  have h1 : IsUnit (Subring.inclusion hle (f.rangeRestrict x)) := hx
  have h2 : IsUnit (f.rangeRestrict x) := hloc.map_nonunit _ h1
  have : IsLocalHom f.rangeRestrict := IsLocalHom.of_surjective _ f.rangeRestrict_surjective
  exact this.map_nonunit _ h2

private theorem exists_common_residue_extension (A : Type) [CommRing A] [IsLocalRing A] (K L : Type) [Field K] [Field L]
    (f : A →+* K) (hf : ∀ x ∈ maximalIdeal A, f x = 0) (g : A →+* L) (hg : ∀ x ∈ maximalIdeal A, g x = 0) :
    ∃ (M : Type) (_ : Field M) (p : K →+* M) (q : L →+* M), p.comp f = q.comp g := by
  let f' : ResidueField A →+* K := Ideal.Quotient.lift (maximalIdeal A) f hf
  let g' : ResidueField A →+* L := Ideal.Quotient.lift (maximalIdeal A) g hg
  letI := f'.toAlgebra
  letI := g'.toAlgebra
  haveI : Nontrivial (K ⊗[ResidueField A] L) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain _ K L f'.injective g'.injective
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[ResidueField A] L)
  have key : ∀ x, f x ⊗ₜ[ResidueField A] (1 : L) = (1 : K) ⊗ₜ[ResidueField A] g x := by
    intro x
    have e1 : f x = algebraMap (ResidueField A) K (residue A x) := rfl
    have e2 : g x = algebraMap (ResidueField A) L (residue A x) := rfl
    rw [e1, e2, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  exact ⟨_ ⧸ m, Ideal.Quotient.field m, (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom,
    (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom,
    RingHom.ext fun x => congrArg (Ideal.Quotient.mk m) (key x)⟩

open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator in
private theorem eq_torus_of_classify (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (G : Over (Sp R)) [GrpObj G]
    [IsCommMonObj G] (D : DegData R (maximalIdeal R)) (A₀ : PolAV (Sp (FractionRing R)))
    (U : Unif (maximalIdeal R) D A₀ G) (N : Over (Sp R)) (g₀ : GtPt D.toPre N) (x₀ : N ⟶ G)
    (hform : FormalEq U.toUnifPre x₀ g₀) (B B' : Type) [CommRing B] [CommRing B'] (a : R →+* B)
    (ha : ∀ x ∈ maximalIdeal R ^ (0 + 1), a x = 0) (f : B →+* B') (G₀ : Over (Sp B)) [GrpObj G₀]
    (φ : G₀.left ⟶ G.left) (h₀ : IsGrpPullback G₀ G (spMap a) φ) (τ : Multiplicative D.toPre.X →* B'ˣ)
    (z : Over.mk (spMap f) ⟶ splitTorus (Sp B) D.toPre.X)
    (hz : ∀ χ, GlobalTheory.UU.chV z χ = unitOn (τ (Multiplicative.ofAdd χ)))
    (g : GtPt D.toPre (Over.mk (spMap (f.comp a)))) (hg : ∀ χ, TorusVal g χ (unitOn (τ (Multiplicative.ofAdd χ))))
    (h : Over.mk (spMap (f.comp a)) ⟶ N) (hpull : GtPt.IsPull h.left g₀ g) :
    h.left ≫ x₀.left = (z ≫ GlobalTheory.TorusPart.gtTorus (U.gt 0) ha h₀).left ≫ φ := by
  have hρ := ha
  have hρ' : ∀ x ∈ maximalIdeal R ^ (0 + 1), (f.comp a) x = 0 := fun x hx => by
    rw [RingHom.comp_apply, ha x hx, map_zero]
  have eR : (z ≫ GlobalTheory.TorusPart.gtTorus (U.gt 0) ha h₀).left ≫ φ =
      (z.left ≫ GlobalTheory.SplitTorus.bcMap (GlobalTheory.TorusPart.thickPt 0 hρ) D.toPre.X ≫ (U.gt 0).i.left) ≫
        pullback.fst G.hom (thick R (maximalIdeal R) 0) := by
    rw [Over.comp_left, Category.assoc]
    have k := GlobalTheory.TorusPart.gtTorus_left (U.gt 0) hρ h₀
    exact (congrArg (z.left ≫ ·) k).trans (by simp only [Category.assoc])
  have hN : (h.left ≫ x₀.left) ≫ G.hom = GlobalTheory.TorusPart.thickPt 0 hρ' ≫ thick R (maximalIdeal R) 0 := by
    rw [GlobalTheory.TorusPart.thickPt_thick, Category.assoc, Over.w x₀, Over.w h]; rfl
  let y₁ : Sp B' ⟶ (thickObj R (maximalIdeal R) 0 G).left :=
    pullback.lift (h.left ≫ x₀.left) (GlobalTheory.TorusPart.thickPt 0 hρ') hN
  let y₂ : Sp B' ⟶ (thickObj R (maximalIdeal R) 0 G).left :=
    z.left ≫ GlobalTheory.SplitTorus.bcMap (GlobalTheory.TorusPart.thickPt 0 hρ) D.toPre.X ≫ (U.gt 0).i.left
  have e₁ : h.left ≫ x₀.left = y₁ ≫ pullback.fst G.hom (thick R (maximalIdeal R) 0) :=
    (pullback.lift_fst _ _ _).symm
  have hP := (GlobalTheory.TorsionFormCompare.formalEq_iff U.toUnifPre x₀ g₀).1 hform
  have hc := hP 0 (Sp B') h.left y₁ e₁.symm
  obtain ⟨hb, hv⟩ := (GlobalTheory.FormalPoint.hasCoords_iff _ 0 g₀ h.left y₁).1 hc
  suffices hy : y₁ = y₂ by rw [eR, e₁, hy]
  refine GlobalTheory.TorusCoord.ext_of_val (U.gt 0) y₁ y₂ ?_ ?_
  · rw [hb, ← hpull.1, (hg 0).1, GlobalTheory.TorusCoord.pG_left]
    have hk : (U.gt 0).i.left ≫ (U.gt 0).q.left =
        (splitTorus _ D.toPre.X).hom ≫ eSec (thickObj R (maximalIdeal R) 0 D.toPre.P.A) := by
      have := congrArg Over.Hom.left (U.gt 0).isKernel.w
      rw [Over.comp_left, Over.comp_left] at this
      exact this
    have hE : eSec (thickObj R (maximalIdeal R) 0 D.toPre.P.A) ≫
        pullback.fst D.toPre.P.A.hom (thick R (maximalIdeal R) 0) =
        thick R (maximalIdeal R) 0 ≫ eSec D.toPre.P.A :=
      GlobalTheory.UnitValue.eSec_pullback_fst _ _
    have hz' : z.left ≫ (splitTorus (Sp B) D.toPre.X).hom = spMap f := Over.w z
    have hfa : spMap f ≫ spMap a = spMap (f.comp a) := by
      simp only [spMap, ← Spec.map_comp]; rfl
    simp only [y₂, Category.assoc]
    rw [reassoc_of% hk, hE, ← Category.assoc (GlobalTheory.SplitTorus.bcMap _ _), GlobalTheory.SplitTorus.bcMap_hom,
      Category.assoc, reassoc_of% (GlobalTheory.TorusPart.thickPt_thick hρ), reassoc_of% hz', reassoc_of% hfa]
    rfl
  · intro χ w J hJ
    rw [hv χ w J hJ]
    have l₁ : val (g₀.s χ) h.left w J = gm (𝟙 _) w ⊤ (unitOn (τ (Multiplicative.ofAdd χ))) := by
      have c₁ := val_corr hJ (hpull.2 χ) (𝟙 _)
      rw [val_pull hJ, Category.id_comp] at c₁
      exact c₁.symm.trans (GlobalTheory.TorusTorsion.TorusVal.val_eq (hg χ) (𝟙 _) hJ)
    rw [l₁]
    let Z₀ : Over (Spec (CommRingCat.of (R ⧸ maximalIdeal R ^ (0 + 1)))) :=
      Over.mk ((z.left ≫ GlobalTheory.SplitTorus.bcMap (GlobalTheory.TorusPart.thickPt 0 hρ) D.toPre.X) ≫
        (splitTorus _ D.toPre.X).hom)
    let τ' : Z₀ ⟶ splitTorus _ D.toPre.X :=
      Over.homMk (z.left ≫ GlobalTheory.SplitTorus.bcMap (GlobalTheory.TorusPart.thickPt 0 hρ) D.toPre.X) rfl
    have k := GlobalTheory.TorusCoord.val_t_act (U.gt 0) τ' 1 χ (𝟙 Z₀.left) w J hJ
    have k₁ : 𝟙 Z₀.left ≫ (τ' ≫ (U.gt 0).i * 1).left = y₂ := by
      rw [_root_.mul_one, Category.id_comp, Over.comp_left]
      simp only [τ', y₂, Over.homMk_left, Category.assoc]
    have k₂ : val ((U.gt 0).t χ) (𝟙 Z₀.left ≫ (1 : Z₀ ⟶ thickObj R (maximalIdeal R) 0 G).left) w J = 1 := by
      have e : (1 : Z₀ ⟶ thickObj R (maximalIdeal R) 0 G).left = Z₀.hom ≫ eSec (thickObj R (maximalIdeal R) 0 G) := by
        rw [Hom.one_def, Over.comp_left]; rfl
      rw [e, Category.id_comp, ← val_pull hJ, val_corr hJ ((U.gt 0).t_unit χ), val_one]
    have k₃ : GlobalTheory.splitTorusPointsEquiv _ D.toPre.X Z₀ τ' (Multiplicative.ofAdd χ) =
        unitOn (τ (Multiplicative.ofAdd χ)) := by
      refine Units.ext ?_
      rw [← hz χ, GlobalTheory.splitTorusPointsEquiv_val, GlobalTheory.UU.chV_val, GlobalTheory.SplitTorus.charUnit_val,
        GlobalTheory.SplitTorus.charUnit_val]
      simp only [τ', Over.homMk_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        GlobalTheory.SplitTorus.bcMap_appTop_chi]
    rw [k₁, k₂, k₃, _root_.mul_one] at k
    exact k.symm

private theorem toric_torsion_sections :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.Mum.Base R →
    ∀ (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G →
    ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R)))
    (U : Unif (maximalIdeal R) D A G) (k : ℕ), 1 ≤ k →
    ∃ s : ∀ (B : Type) [CommRing B] (a : R →+* B) (τ : Multiplicative D.toPre.X →* Bˣ),
        τ ^ k = 1 → (Over.mk (spMap a) ⟶ G),
      (∀ (B : Type) [CommRing B] (a : R →+* B) τ h, s B a τ h ^ k = 1) ∧
      (∀ (B B' : Type) [CommRing B] [CommRing B'] (a : R →+* B) (a' : R →+* B')
        (f : B →+* B') τ h τ' h', a' = f.comp a → (∀ χ, (τ' χ : B') = f (τ χ : B)) →
        (s B' a' τ' h').left = spMap f ≫ (s B a τ h).left) ∧
      (∀ (B B' : Type) [CommRing B] [CommRing B'] (a : R →+* B)
        (ha : ∀ x ∈ maximalIdeal R ^ (0 + 1), a x = 0) (a' : R →+* B') (f : B →+* B')
        (G₀ : Over (Sp B)) [GrpObj G₀] (φ : G₀.left ⟶ G.left) (h₀ : IsGrpPullback G₀ G (spMap a) φ)
        τ h (z : Over.mk (spMap f) ⟶ splitTorus (Sp B) D.toPre.X),
        a' = f.comp a → (∀ χ, GlobalTheory.UU.chV z χ = unitOn (τ (Multiplicative.ofAdd χ))) →
        (s B' a' τ h).left = (z ≫ GlobalTheory.TorusPart.gtTorus (U.gt 0) ha h₀).left ≫ φ) ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (a : R →+* F)
        τ h (q : QkPt D.toPre F k) (x : TFK (R := R) F ⟶ A.A),
        a = (algebraMap (FractionRing R) F).comp (algebraMap R (FractionRing R)) →
        q.y = 0 → GlobalTheory.UT.IsTor τ q.g → QkToAkU U.toUnifPre F k q x →
        x.left ≫ genMap U = (s F a τ h).left := by
  intro R _ _ _ hR G _ _ hG D A U k hk
  obtain ⟨N, g₀, x₀, hfin, -, -, hU, htors, hform⟩ := GlobalTheory.ToricTorsionUnif.exists_torsion_toG R hR G D A U k hk
  let u : ∀ (B : Type) [CommRing B] (_ : Multiplicative D.toPre.X →* Bˣ),
      D.toPre.X →+ Additive Γ(Sp B, ⊤)ˣ := fun B _ τ =>
    AddMonoidHom.mk' (fun χ => Additive.ofMul (unitOn (τ (Multiplicative.ofAdd χ)))) (fun χ χ' => by
      simp only [ofAdd_add, map_mul, unitOn, ofMul_mul])
  have hu : ∀ (B : Type) [CommRing B] (τ : Multiplicative D.toPre.X →* Bˣ), τ ^ k = 1 → k • u B τ = 0 := by
    intro B _ τ hτ
    refine AddMonoidHom.ext fun χ => Additive.toMul.injective ?_
    have e : (τ (Multiplicative.ofAdd χ)) ^ k = 1 := by rw [← MonoidHom.pow_apply, hτ, MonoidHom.one_apply]
    simp only [u, AddMonoidHom.nsmul_apply, AddMonoidHom.mk'_apply, toMul_nsmul, toMul_ofMul, unitOn, ← map_pow, e,
      map_one, AddMonoidHom.zero_apply, toMul_zero]
  have ex : ∀ (B : Type) [CommRing B] (a : R →+* B) (τ : Multiplicative D.toPre.X →* Bˣ),
      ∃ g : GtPt D.toPre (Over.mk (spMap a)), ∀ χ, GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator.TorusVal g χ (unitOn (τ (Multiplicative.ofAdd χ))) := by
    intro B _ a τ
    obtain ⟨g, hg⟩ := GlobalTheory.TorusTorsion.exists_torusPt (D := D.toPre) (T := Over.mk (spMap a)) (u B τ)
    exact ⟨g, hg⟩
  choose gT hgT using ex
  have ex₂ : ∀ (B : Type) [CommRing B] (a : R →+* B) (τ : Multiplicative D.toPre.X →* Bˣ), τ ^ k = 1 →
      ∃! h : Over.mk (spMap a) ⟶ N, GtPt.IsPull h.left g₀ (gT B a τ) := by
    intro B _ a τ hτ
    obtain ⟨g', h₁, h₂⟩ := GlobalTheory.TorusTorsion.exists_nsmul_zero k (u B τ) (hu B τ hτ) (T := Over.mk (spMap a))
      (g := gT B a τ) (hgT B a τ)
    exact hU _ _ ⟨g', h₁, h₂⟩
  choose hT hhT hTu using ex₂
  refine ⟨fun B _ a τ hτ => hT B a τ hτ ≫ x₀, fun B _ a τ hτ => ?_,
    fun B B' _ _ a a' f τ hτ τ' hτ' ha hτf => ?_, fun B B' _ _ a ha a' f G₀ _ φ h₀ τ hτ z ha' hz => ?_,
    fun F _ _ _ a τ hτ q x ha hq hqt hx => ?_⟩
  · show (hT B a τ hτ ≫ x₀) ^ k = 1
    rw [← MonObj.comp_pow, htors, MonObj.comp_one]
  · subst ha
    let ρ : Over.mk (spMap (f.comp a)) ⟶ Over.mk (spMap a) :=
      Over.homMk (spMap f) (GlobalTheory.ToricTorsionSec.spMap_comp a f).symm
    have hρ : GtPt.IsPull ρ.left (gT B a τ) (gT B' (f.comp a) τ') :=
      GlobalTheory.TorusTorsion.isPull_of_units ρ (hgT B a τ) (hgT B' _ τ') fun χ => by
        refine (GlobalTheory.ToricTorsionSec.appTop_unitOn f _).trans ?_
        congr 2
        exact Units.ext (hτf _).symm
    have e := hTu B' _ τ' hτ' (ρ ≫ hT B a τ hτ) (GlobalTheory.ToricTorsionSec.isPull_trans (hhT B a τ hτ) hρ)
    show (hT B' (f.comp a) τ' hτ' ≫ x₀).left = spMap f ≫ (hT B a τ hτ ≫ x₀).left
    rw [← e]
    rfl
  · subst ha'
    exact eq_torus_of_classify R G D A U N g₀ x₀ hform B B' a ha f G₀ φ h₀ τ z hz
      (gT B' _ τ) (hgT B' _ τ) (hT B' _ τ hτ) (hhT B' _ τ hτ)
  · subst ha
    have hx' : GlobalTheory.FlatTors.OverGen F N (hT F _ τ hτ).left :=
      (Over.w (hT F _ τ hτ)).trans (GlobalTheory.ToricTorsionSec.spMap_comp _ _)
    have hp := GlobalTheory.ToricTorsionSec.isPullF_trans (hhT F _ τ hτ)
      (GlobalTheory.ToricTorsionSec.isPullF_torusPt τ (gT F _ τ) (hgT F _ τ) q.g hqt)
    rw [Category.id_comp] at hp
    obtain ⟨a', ha', hq'⟩ := GlobalTheory.ToricTorsionUnif.generic R hR G hG D A U k hk N g₀ x₀ hfin htors hform F _ hx' q hq hp
    obtain rfl := GlobalTheory.TorsionImage.qkToAkU_unique GlobalTheory.abelianSchemeLaws_all.1 GlobalTheory.abelianSchemeLaws_all.2 R
      (maximalIdeal R) hR.1 D A G hG U F k hk q x a' hx hq'
    show x.left ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK R) = (hT F _ τ hτ ≫ x₀).left
    rw [ha', Over.comp_left]

theorem solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R],
    GlobalTheory.Mum.Base R → ∀ (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G],
    IsSemiAbelian G → ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R)))
    (U : Unif (maximalIdeal R) D A G) (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V],
    GlobalTheory.Mum.Base V → ∀ (G' : Over (Sp V)) [GrpObj G'] [IsCommMonObj G'],
    IsSemiAbelian G' → ∀ (D' : DegData V (maximalIdeal V)) (A' : PolAV (Sp (FractionRing V)))
    (U' : Unif (maximalIdeal V) D' A' G') (g : R →+* V) (β : G'.left ⟶ G.left),
    IsGrpPullback G' G (spMap g) β → ∀ ρ, Spread U U' g β ρ → TorMatch U U' g β ρ := by
  intro R _ _ _ hR G _ _ hG D A U V _ _ _ hV G' _ _ hG' D' A' U' g β hβ ρ hsp
  obtain ⟨V₁, _, _, _, ψ, G₁, _, _, φ₁, Ω, _, α, b, hb, GΩ, _, n, hn, n', hn', j, G₀, _, m₀, hm₀, h₀, hm₀',
    hψ, hφ₁, hj, hα, hαψ, hcomm, hpull, hpt⟩ := hsp
  intro F _ _ _ _ hF k hk τ τ' q q' a a' hτ'k hτρ hqy hqt hq'y hq't hQ hQ'
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hk
    · exact hpos
  obtain ⟨_, hsm, _, _, _, _⟩ := id hG
  obtain ⟨s, hpow, hnat, htor, hgen⟩ := toric_torsion_sections R hR G hG D A U k hk1
  obtain ⟨s', hpow', hnat', htor', hgen'⟩ := toric_torsion_sections V hV G' hG' D' A' U' k hk1
  let ρm : Multiplicative D.toPre.X →* Multiplicative D'.toPre.X := AddMonoidHom.toMultiplicative ρ
  have hτeq : τ = τ'.comp ρm := MonoidHom.ext fun χ => hτρ (Multiplicative.toAdd χ)
  subst hτeq
  have hτk := pow_eq_one_comp τ' ρm k hτ'k
  rw [hgen F _ _ hτk q a rfl hqy hqt hQ, ← Category.assoc, hgen' F _ τ' hτ'k q' a' rfl hq'y hq't hQ']

  obtain ⟨O, φ, hφ, hφv⟩ := exists_local_valuation_lift V F ((algebraMap (FractionRing V) F).comp (algebraMap V (FractionRing V)))
  obtain ⟨τ'O, hτ'O, eO⟩ := lift_torsion_units F O D'.toPre.X k hk1 τ' hτ'k
  have hτO := pow_eq_one_comp τ'O ρm k hτ'O

  obtain ⟨Ω', _, σ, c₀, hσ⟩ := exists_common_residue_extension V Ω (ResidueField O) b (fun x hx => hb x (by simpa using hx))
    ((residue O).comp φ) (fun x hx => (IsLocalRing.residue_eq_zero_iff _).mpr (map_nonunit φ x hx))
  let c : O →+* Ω' := c₀.comp (residue O)
  have hc : IsLocalHom c := ⟨fun x hx => by
    by_contra hne
    have h0 : residue O x = 0 := (IsLocalRing.residue_eq_zero_iff x).mpr hne
    have h1 : c x = 0 := by simp only [c, RingHom.comp_apply, h0, map_zero]
    rw [h1] at hx
    exact not_isUnit_zero hx⟩
  have hcφ : c.comp φ = σ.comp b := hσ.symm

  obtain ⟨O₁, u, hu, hu'⟩ := exists_local_valuation_lift V₁ Ω' (σ.comp α)
  have hwu : O₁.subtype.comp u = σ.comp α := RingHom.ext hu'
  let τ'Ω : Multiplicative D'.toPre.X →* Ω'ˣ := (Units.map c.toMonoidHom).comp τ'O
  have hτ'Ω : τ'Ω ^ k = 1 := pow_eq_one_map _ τ'O k hτ'O
  have hτΩ := pow_eq_one_comp τ'Ω ρm k hτ'Ω
  obtain ⟨τW, hτW, eW⟩ := lift_torsion_units Ω' O₁ D'.toPre.X k hk1 τ'Ω hτ'Ω
  have hτWR := pow_eq_one_comp τW ρm k hτW
  obtain ⟨z, hz⟩ := GlobalTheory.ToricOverField.exists_point (A := V₁) u τW
  haveI := hj
  have hkW : IsUnit (k : O₁) := by simpa using hk.map (u.comp ψ)
  have hkO : IsUnit (k : O) := by simpa using hk.map (φ.comp g)
  have hloc := section_over_local R G hG D A U k s hpow hnat htor D'.toPre.X ρ V₁ ψ G₁ φ₁ hφ₁ j G₀ m₀ hm₀ h₀
    (m₀ ≫ φ₁) hm₀' rfl hpt O₁ u hu hkW τW (τW.comp ρm) hτWR hτW (fun χ => rfl) z hz
  have hfld := section_over_field V G' D' A' U' k s' htor' R G β V₁ G₁ φ₁ Ω α b hb GΩ n hn n' hn' j hpull hcomm
    Ω' σ (c.comp φ) hcφ O₁ u O₁.subtype hwu τW τ'Ω hτ'Ω (fun χ => by rw [← eW]; try rfl) z hz
  have hcomp : c.comp (φ.comp g) = O₁.subtype.comp (u.comp ψ) := by
    refine RingHom.ext fun r => ?_
    have h1 := congrArg (fun f => f (g r)) hcφ
    have h2 := congrArg (fun f => f r) hαψ
    have h3 := congrArg (fun f => f (ψ r)) hwu
    simp only [RingHom.comp_apply] at h1 h2 h3 ⊢
    rw [h1, ← h2, h3]
  have hx1 := hnat O₁ Ω' (u.comp ψ) (c.comp (φ.comp g)) O₁.subtype (τW.comp ρm) hτWR (τ'Ω.comp ρm) hτΩ hcomp
    (fun χ => by rw [← eW]; try rfl)
  obtain ⟨e, he⟩ := GlobalTheory.LiePull.exists_pushEquiv hβ (Over.mk (spMap φ)) (spMap (φ.comp g))
    (spMap_comp_ringHom' g φ)
  have hxy : s O (φ.comp g) (τ'O.comp ρm) hτO = e (s' O φ τ'O hτ'O) := by
    refine GlobalTheory.LocalRigid.eq_of_pow_eq_of_closedPoint (Sp R) G hsm O (spMap (φ.comp g)) k hkO _ _ ?_ Ω' c hc ?_
    · rw [hpow O (φ.comp g) _ hτO, ← map_pow e, hpow' O φ τ'O hτ'O, map_one]
    · rw [he, ← hnat O Ω' (φ.comp g) (c.comp (φ.comp g)) c _ hτO _ hτΩ rfl (fun χ => rfl), ← Category.assoc,
        ← hnat' O Ω' φ (c.comp φ) c τ'O hτ'O τ'Ω hτ'Ω rfl (fun χ => rfl), hfld, hx1, hloc]
  have haR : (algebraMap (FractionRing R) F).comp (algebraMap R (FractionRing R)) = O.subtype.comp (φ.comp g) := by
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply]
    rw [hF r]
    exact (hφv (g r)).symm
  have haV : (algebraMap (FractionRing V) F).comp (algebraMap V (FractionRing V)) = O.subtype.comp φ :=
    RingHom.ext fun x => (hφv x).symm
  rw [hnat O F (φ.comp g) _ O.subtype _ hτO _ hτk haR (fun χ => by rw [← eO]; try rfl),
    hnat' O F φ _ O.subtype τ'O hτ'O τ' hτ'k haV (fun χ => by rw [← eO]; try rfl), hxy, he, Category.assoc]

end
