-- Prove2me | Theorems.hex_28.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Flat_KerGeom_ker_data
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.KerGeom.ker_data
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:14:14.794889+00:00
-- url     : https://prove2.me/theorems/28a2b11c-7078-5fbc-9ab4-1cd4adfd1d28
-- title:
--   Ker Geom: ker data
-- statement:
--   The Ker Geom construction uses the ker data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperGroupGermFiniteSubscheme.lean#L19-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperGroupGermFiniteSubscheme.lean#L19-L140

import Mathlib
import Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_80.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperGroupGermFiniteSubscheme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.KerGeom
open PositivityTheory.Xgn.JetKernelRank Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.GermD ReciprocityTheory.ChartRestriction.G.DVR TensorProduct Algebra.TensorProduct TrivSqZeroExt
local notation "hm" φ:max => Formalism.L2.Pj.homAt (𝟙 (Sp _)) φ

theorem GlobalTheory.CompanionTheory.Ar.Flat.KerGeom.ker_data (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)]
    (hs : ∀ a : 𝓞 E, star a = H.bar a) (k : Type) [Field k] [IsAlgClosed k] (t : SAB H (Sp k))
    (hpr : IsProper t.G.hom) (hK : Out.KTriv t.G t.PP.L) (d : ℕ) (g : GermAt t (𝟙 (Sp k)) d) (a : 𝓞 E)
    (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A] (i : Sp A ⟶ t.G.left)
    (hp : IsPullback i (spMap (algebraMap k A)) (t.act.act a).left (η[t.G]).left) {r s : ℕ}
    (u : Fin s → Fin d → k) (v : Fin r → Fin d → k) (lu : LinearIndependent k u) (lv : LinearIndependent k v)
    (hu : ∀ j, (rho g.B a).mulVec (u j) = 0) (hv : ∀ i, (rho g.B (H.bar a)).mulVec (v i) = 0) :
    ∃ (κ : Ov k A ⟶ t.G), κ ≫ t.act.act a = 1 ∧
      (∀ (T : Over (Sp k)) (x : T ⟶ t.G), x ≫ t.act.act a = 1 → ∃! y : T ⟶ Ov k A, y ≫ κ = x) ∧
      ∃ (Δ : A →ₐ[k] A ⊗[k] A) (e : A →ₐ[k] k) (f : Fin r → A) (D : Fin s → A →ₗ[k] k),
        hm Δ ≫ κ = (hm (includeLeft : A →ₐ[k] A ⊗[k] A) ≫ κ) * (hm includeRight ≫ κ) ∧ hm e ≫ κ = 1 ∧
        (∀ i, Δ (f i) = f i ⊗ₜ[k] 1 + 1 ⊗ₜ[k] f i) ∧ LinearIndependent k f ∧
        (∀ i x y, D i (x * y) = e x * D i y + D i x * e y) ∧ LinearIndependent k D ∧
        ∀ j i, D j (f i) = u j ⬝ᵥ (bil (g.B.ad a) 1 1).mulVec (v i) := by sorry
