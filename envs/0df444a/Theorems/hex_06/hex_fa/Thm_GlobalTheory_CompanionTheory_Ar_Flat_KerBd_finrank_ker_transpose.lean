-- Prove2me | Theorems.hex_06.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Flat_KerBd_finrank_ker_transpose
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.KerBd.finrank_ker_transpose
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:31:42.956202+00:00
-- url     : https://prove2.me/theorems/06fa70cb-ea5e-5fad-89c1-624ac9fc227c
-- title:
--   Ker Bd: finrank ker transpose
-- statement:
--   The Ker Bd construction uses the finrank ker transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperMultiplicationKernel.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperMultiplicationKernel.lean#L33-L44

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveDerivationPairingStatement
import Definitions.hex_5a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperGroupGermFiniteSubschemeStatement
import Definitions.hex_78.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperMultiplicationKernel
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.KerBd
variable {k : Type} [Field k] {d : ℕ} {O : Type} [CommRing O] [StarRing O]

theorem GlobalTheory.CompanionTheory.Ar.Flat.KerBd.finrank_ker_transpose (M : Matrix (Fin d) (Fin d) k) :
    Module.finrank k (LinearMap.ker (Matrix.toLin' M.transpose)) =
      Module.finrank k (LinearMap.ker (Matrix.toLin' M)) := by sorry
