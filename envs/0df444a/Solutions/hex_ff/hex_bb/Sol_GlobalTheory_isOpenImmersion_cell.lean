-- Prove2me | solution 1 for GlobalTheory.isOpenImmersion_cell
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:03:00.239612+00:00
-- url     : https://prove2.me/submissions/e2be7f52-e952-403a-ab1f-69d9e4e87180

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_70.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLuDecompositionExists
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersionStatement
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Theorems.hex_d5.hex_89.Thm_GlobalTheory_FlagZ_flagPt_eq_comp_cell
import Theorems.hex_b3.hex_79.Thm_GlobalTheory_FlagZ_flagPt_univGL
import Theorems.hex_fb.hex_4e.Thm_GlobalTheory_ProjPoint_SpecMap_ofHom
import Theorems.hex_34.hex_20.Thm_GlobalTheory_T_schubert_cell_point_immersion
import Theorems.hex_45.hex_f5.Thm_GlobalTheory_det_submatrix_mul_eq_sum_minors
import Theorems.hex_f4.hex_eb.Thm_GlobalTheory_exists_blockLower_mul_blockUpper
import Theorems.hex_cc.hex_11.Thm_GlobalTheory_rowPermGL_mul_apply
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.FlagZ
section Ring
variable (ι : Type) [Fintype ι] (N : ℕ) {A B : Type} [CommRing A] [CommRing B]
variable {ι N}
end Ring
end GlobalTheory.FlagZ
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.FlagZ
section Ring
variable (ι : Type) [Fintype ι] (N : ℕ) {A B : Type} [CommRing A] [CommRing B]
variable {ι N}
end Ring
end GlobalTheory.FlagZ
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.FlagZ
section Ring
variable (ι : Type) [Fintype ι] (N : ℕ) {A B : Type} [CommRing A] [CommRing B]
variable {ι N}
end Ring
end GlobalTheory.FlagZ
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.FlagZ
section Minor
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]
end Minor
end GlobalTheory.FlagZ
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.FlagZ
section Minor
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]
end Minor
end GlobalTheory.FlagZ
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.FlagZ
section Minor
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]
end Minor
end GlobalTheory.FlagZ
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.FlagZ
section Part
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))
  {A B : Type} [CommRing A] [CommRing B]
omit [Fintype ι]
end Part
end GlobalTheory.FlagZ
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
section
variable (c : R →+* A) (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤)
include hv
end
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
section
variable (c : R →+* A) (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤)
end
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.FlagZ
section Part
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))
  {A B : Type} [CommRing A] [CommRing B]
omit [Fintype ι]
end Part
end GlobalTheory.FlagZ
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.FlagZ
section Part
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))
  {A B : Type} [CommRing A] [CommRing B]
end Part
end GlobalTheory.FlagZ
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.FlagZ
section Part
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))
  {A B : Type} [CommRing A] [CommRing B]
end Part
end GlobalTheory.FlagZ
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
namespace GlobalTheory
theorem leading_minor_univGL_ne_zero {ι : Type} [Fintype ι] {N : ℕ} (σ : Equiv.Perm (Fin N)) (τ : ι) (k : ℕ)
    (hk : k ≤ N) :
    ((rowPermGL _ σ.symm * univGL ι N τ).1.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := fun h => by
  have e := congrArg (evalGL fun _ : ι => rowPermGL ℤ σ) h
  rw [map_zero, RingHom.map_det] at e
  have e' : (evalGL fun _ : ι => rowPermGL ℤ σ).mapMatrix
      ((rowPermGL _ σ.symm * univGL ι N τ).1.submatrix (Fin.castLE hk) (Fin.castLE hk)) = 1 := by
    rw [← submatrix_one (α := ℤ) _ (Fin.castLE_injective hk)]
    ext i j
    rw [RingHom.mapMatrix_apply, map_apply, submatrix_apply, submatrix_apply, rowPermGL_mul_apply, univGL_apply,
      evalGL_X]
    change (1 : Matrix (Fin N) (Fin N) ℤ) (σ (σ.symm _)) _ = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [e', det_one] at e
  exact one_ne_zero e
end GlobalTheory
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
namespace GlobalTheory
theorem exists_generic_comp_orbit_eq_comp_cell {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι)
    (l : κ → Fin (N + 1)) (w : ι → Equiv.Perm (Fin N)) :
    ∃ s : Sp (FractionRing (GLRing ι N)) ⟶ Sp (CellRing a l),
      spMap (algebraMap (GLRing ι N) (FractionRing (GLRing ι N))) ≫ orbit a l = s ≫ cell a l w := by
  set K := FractionRing (GLRing ι N)
  set φ := algebraMap (GLRing ι N) K
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have h (τ : ι) := exists_blockLower_mul_blockUpper K N {s | ∃ k, a k = τ ∧ (l k : ℕ) = s}
    (GeneralLinearGroup.map φ (rowPermGL _ (w τ).symm * univGL ι N τ)) fun k hk => by
      refine Ne.isUnit fun h => leading_minor_univGL_ne_zero (w τ) τ k hk (hφ ?_)
      rw [map_zero, RingHom.map_det]
      exact h
  choose L b hLb hL hb using h
  have hB (τ : ι) (i j : Fin N) : Below a l τ i j ↔
      ∃ s ∈ {s | ∃ k, a k = τ ∧ (l k : ℕ) = s}, (j : ℕ) < s ∧ s ≤ (i : ℕ) :=
    ⟨fun ⟨k, h₁, h₂⟩ => ⟨_, ⟨k, h₁, rfl⟩, h₂⟩, fun ⟨_, ⟨k, h₁, h₂⟩, h₃⟩ => ⟨k, h₁, h₂ ▸ h₃⟩⟩
  refine ⟨_, Eq.trans ?_ (flagPt_eq_comp_cell a l w (fun τ => rowPermGL K (w τ) * L τ) b
    (fun τ i j hij => by rw [rowPermGL_mul_apply]; exact hL τ _ _ (mt (hB _ _ _).2 hij))
    fun τ i j hij => hb τ i j ((hB _ _ _).1 hij))⟩
  rw [← flagPt_univGL, spMap_flagPt]
  congr 1
  funext τ
  rw [Pi.mul_apply, mul_assoc, ← hLb]
  ext i j
  rw [rowPermGL_mul_apply, GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply, rowPermGL_mul_apply,
    Equiv.symm_apply_apply]
end GlobalTheory
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
namespace GlobalTheory
theorem schemeDominant_cell {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι)
    (l : κ → Fin (N + 1)) (w : ι → Equiv.Perm (Fin N)) : IsSchemeTheoreticallyDominant (cell a l w) := by
  obtain ⟨s, hs⟩ := exists_generic_comp_orbit_eq_comp_cell a l w
  have : IsSchemeTheoreticallyDominant (spMap (algebraMap (GLRing ι N) (FractionRing (GLRing ι N)))) :=
    (schemeDominant_specMap_iff (CommRingCat.ofHom _)).2 (IsFractionRing.injective _ _)
  have : IsSchemeTheoreticallyDominant (s ≫ cell a l w) :=
    ⟨by rw [← hs, ker_comp_of_schemeDominant, Scheme.Hom.ker_eq_bot]⟩
  exact schemeDominant_of_comp s _
end GlobalTheory
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory
theorem solution (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1))
    (w : ι → Equiv.Perm (Fin N)) : IsOpenImmersion (cell a l w) := by
  have : IsImmersion (cell a l w ≫ plEmb a l) := by
    rw [cell, flagPt_plEmb]
    exact GlobalTheory.T.schubert_cell_point_immersion ι κ N a l w
  have : IsImmersion (cell a l w) := IsImmersion.of_comp _ (plEmb a l)
  have : QuasiCompact (cell a l w) := quasiCompact_of_noetherianSpace_source _
  have : IsIso (cell a l w).imageι := (isIso_imageι_iff _).2 (schemeDominant_cell a l w)
  have := isOpenImmersion_toImage (cell a l w)
  rw [← (cell a l w).toImage_imageι]
  infer_instance
