-- Prove2me | Theorems.hex_38.hex_ea.Thm_GlobalTheory_CompanionTheory_Ggeo_DualFibre_fderiv_eq_zero_of_affine
-- name    : GlobalTheory.CompanionTheory.Ggeo.DualFibre.fderiv_eq_zero_of_affine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:00:18.092971+00:00
-- url     : https://prove2.me/theorems/38ea3b3b-d5aa-55de-912e-5f8644d41f1e
-- title:
--   Dual Fibre: fderiv eq zero of affine
-- statement:
--   The Dual Fibre construction uses the fderiv eq zero of affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicUniformizationDiffUnique.lean#L106-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicUniformizationDiffUnique.lean#L106-L140

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ContinuousOnValue
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponent
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSectionsProportionalOfCoordinates
import Definitions.hex_9d.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicUniformizationDiffUnique
import Theorems.hex_83.hex_27.Thm_GlobalTheory_AdaptedCoord_fderiv_eq_zero_of_affine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.DualFibre
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)

theorem GlobalTheory.CompanionTheory.Ggeo.DualFibre.fderiv_eq_zero_of_affine (D : Fin g → ℂ) (U : A.left.Opens) (hU : IsAffineOpen U)
    (h0 : ⊤ ≤ (u.ex 0).left ⁻¹ᵁ U)
    (hD : ∀ f : Γ(A.left, U), fderiv ℂ (fun z => valAt' (u.ex z).left U f) 0 D = 0)
    (U₁ : A.left.Opens) (f : Γ(A.left, U₁)) (h1 : ⊤ ≤ (u.ex 0).left ⁻¹ᵁ U₁) :
    fderiv ℂ (fun z => valAt' (u.ex z).left U₁ f) 0 D = 0 := by sorry
