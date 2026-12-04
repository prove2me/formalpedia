-- Prove2me | Theorems.hex_02.hex_0f.Thm_SheetDecomposition_vecAt_of_goodExp
-- name    : SheetDecomposition.vecAt_of_goodExp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:18:41.919513+00:00
-- url     : https://prove2.me/theorems/020f5340-200b-53b5-8d82-40682e6669b2
-- title:
--   Sheet Decomposition: vec At of good Exp
-- statement:
--   The Sheet Decomposition construction uses the vec At of good Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifVec.lean#L94-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifVec.lean#L94-L140

import Definitions.hex_da.hex_48.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVecA
import Definitions.hex_7d.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyPeriodRiemannLattice
import Definitions.hex_f1.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTangentVectorsAffineOpen
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_82.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModelOfIsLieBasis
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.VerticalDeriv GlobalTheory.FibreDeriv

theorem SheetDecomposition.vecAt_of_goodExp (HC : HolCoord) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l : Tor.Level H} {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type}
    [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y) {n g : ℕ} {Λ : Type}
    [AddCommGroup Λ] [Module (𝓞 E) Λ] {R : (Fin n → ℂ) → RiemLat E g Λ} {V : Set (Fin n → ℂ)}
    {z : (Fin n → ℂ) → (Sp ℂ ⟶ 𝔐.X)} {h : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ} (hV : IsOpen V) (hz : IsHolTo V z)
    (hh : ∀ a b, DifferentiableOn ℂ (fun t => h t a b) V) (hd : ∀ t ∈ V, IsUnit (h t).det)
    {e₂ : (Fin n → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ 𝔐.t.G.left)}
    (hE₂ : IsHolTo (V ×ˢ Set.univ) (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => e₂ bz.1 bz.2))
    (G₂ : ∀ t ∈ V, GoodExp 𝔐.t (z t) (R t) (fun x => h t *ᵥ x) (e₂ t)) {t₀ : Fin n → ℂ} (ht₀ : t₀ ∈ V) :
    VecAt 𝔐 R z t₀ := by sorry
