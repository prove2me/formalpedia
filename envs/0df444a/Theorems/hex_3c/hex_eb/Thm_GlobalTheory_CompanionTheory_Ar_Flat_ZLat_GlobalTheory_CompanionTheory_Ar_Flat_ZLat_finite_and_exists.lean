-- Prove2me | Theorems.hex_3c.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZLat_GlobalTheory_CompanionTheory_Ar_Flat_ZLat_finite_and_exists
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat.ZLat.finite_and_exists
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:29:33.088724+00:00
-- url     : https://prove2.me/theorems/3cebb64e-c58b-5df2-992b-f40ebed9f1ad
-- title:
--   ZLat: finite and exists
-- statement:
--   The ZLat construction uses the finite and exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsRegularSectionGenerator.lean#L102-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsRegularSectionGenerator.lean#L102-L144

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_ff.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemRegAtOfCodimOne
import Definitions.hex_6a.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrOrderExistsUnitEqUnitMulZpowIff
import Definitions.hex_aa.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SurjectiveOfDualHomomorphismKernelKilled
import Definitions.hex_f1.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsMaxRatioCleared
import Definitions.hex_be.hex_08.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormalNoethLocalDimOneIsDVR
import Definitions.hex_13.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsRegularSectionGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ZLat
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
open GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat.ZLat
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat.ZLat.finite_and_exists [IsLocallyNoetherian X] [CompactSpace X] (h : IsCptGen ξ) {R : Type} [CommRing R]
    (s : X ⟶ Spec (CommRingCat.of R)) (o : R) (ho : o ∉ (s (genPt ξ)).asIdeal) :
    {p : Cpt ξ | o ∈ (s p.1).asIdeal ∧ ringKrullDim (X.presheaf.stalk p.1) = 1}.Finite ∧
    ∀ q : Cpt ξ, o ∈ (s q.1).asIdeal →
      ∃ p : Cpt ξ, o ∈ (s p.1).asIdeal ∧ ringKrullDim (X.presheaf.stalk p.1) = 1 := by sorry
