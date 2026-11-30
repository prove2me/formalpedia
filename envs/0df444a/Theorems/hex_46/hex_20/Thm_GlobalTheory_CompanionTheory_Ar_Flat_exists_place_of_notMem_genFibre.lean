-- Prove2me | Theorems.hex_46.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_place_of_notMem_genFibre
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.exists_place_of_notMem_genFibre
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:05:43.115134+00:00
-- url     : https://prove2.me/theorems/46200633-585a-5269-bfb9-37044b4741d8
-- title:
--   Flat: exists place of not Mem gen Fibre
-- statement:
--   The Flat construction uses the exists place of not Mem gen Fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsPlaceOfNotMemGenFibre.lean#L50-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsPlaceOfNotMemGenFibre.lean#L50-L79

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_aa.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagDegreeStatement
import Definitions.hex_3f.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BirationalLatticeHeightFormulaStatement
import Definitions.hex_29.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointNormalCoords
import Definitions.hex_a4.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionsTwoComponents
import Definitions.hex_7c.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceOfNotMemGenFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.Ar.Flat.exists_place_of_notMem_genFibre (hN : NormalCpt ξ) (φ : F →+* Ω) {p : Cpt ξ} (hp : p ∉ genFibre ℤ ξ) :
    ∃ v : HeightOneSpectrum (𝓞 F), ∀ a : F, v.valuation F a ≤ 1 → φ a ∈ regAt ξ p := by sorry
