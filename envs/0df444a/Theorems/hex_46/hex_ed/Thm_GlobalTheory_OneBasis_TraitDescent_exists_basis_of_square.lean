-- Prove2me | Theorems.hex_46.hex_ed.Thm_GlobalTheory_OneBasis_TraitDescent_exists_basis_of_square
-- name    : GlobalTheory.OneBasis.TraitDescent.exists_basis_of_square
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:07:05.227935+00:00
-- url     : https://prove2.me/theorems/46edbf77-43eb-591c-9229-28e813dfb8c4
-- title:
--   Trait Descent: exists basis of square
-- statement:
--   The Trait Descent construction uses the exists basis of square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TraitSectionBasisDescendsFiniteDvrExtension.lean#L25-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TraitSectionBasisDescendsFiniteDvrExtension.lean#L25-L67

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_0b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMoveMap
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraitSectionBasisDescendsFiniteDvrExtension
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.TraitDescent
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaSpecialise TopologicalSpace
variable {W K W' K' M₀ M₁ M₀' M₁' : Type} [CommRing W] [CommRing K] [CommRing W'] [CommRing K']
  [AddCommGroup M₀] [Module W M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₀'] [Module W' M₀']
  [AddCommGroup M₁'] [Module K' M₁'] {io : W →+* W'} {a : W →+* K} {a' : W' →+* K'} {io' : K →+* K'}

theorem GlobalTheory.OneBasis.TraitDescent.exists_basis_of_square (p : M₀ →ₛₗ[io] M₀') (j : M₀ →ₛₗ[a] M₁) (q : M₁ →ₛₗ[io'] M₁') (j' : M₀' →ₛₗ[a'] M₁')
    (hr : ∀ y, io' (a y) = a' (io y)) (hio : Function.Injective io) (comm : ∀ x, j' (p x) = q (j x))
    (hj' : Function.Injective j') {m : ℕ} (β : Fin m → W') (u v : Fin m → W) (hu : ∑ k, io (u k) * β k = 1)
    (huv : ∑ k, v k * u k = 1) (hβ : ∀ y, ∃ c : Fin m → W, y = ∑ k, io (c k) * β k)
    (span : ∀ t, ∃ d : Fin m → M₀, t = ∑ k, β k • p (d k))
    (indp : ∀ d : Fin m → M₀, ∑ k, β k • p (d k) = 0 → ∀ k, d k = 0)
    (indq : ∀ d : Fin m → M₁, ∑ k, a' (β k) • q (d k) = 0 → ∀ k, d k = 0)
    {n : ℕ} (b' : Fin n → M₀') (s : Fin n → M₁) (hs : ∀ i, j' (b' i) = q (s i))
    (hb : ∀ t, ∃! c : Fin n → W', t = ∑ i, c i • b' i) :
    ∃ b : Fin n → M₀, (∀ i, j (b i) = s i) ∧ ∀ t, ∃! c : Fin n → W, t = ∑ i, c i • b i := by sorry
