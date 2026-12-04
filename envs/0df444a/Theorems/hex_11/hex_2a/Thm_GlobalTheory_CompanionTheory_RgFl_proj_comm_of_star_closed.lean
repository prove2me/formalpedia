-- Prove2me | Theorems.hex_11.hex_2a.Thm_GlobalTheory_CompanionTheory_RgFl_proj_comm_of_star_closed
-- name    : GlobalTheory.CompanionTheory.RgFl.proj_comm_of_star_closed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:56:42.368049+00:00
-- url     : https://prove2.me/theorems/112a20dc-b0bc-5e87-9dc2-b7e0e04c15ad
-- title:
--   Rg Fl: proj comm of star closed
-- statement:
--   The Rg Fl construction uses the proj comm of star closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FactorizationStatement.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FactorizationStatement.lean#L19-L36

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_b4.hex_d3.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinOfPI
import Definitions.hex_95.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardPolynomialVanishesOnBicommutant
import Definitions.hex_5c.hex_4e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BicommutantRestrictionPrime
import Definitions.hex_68.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NoOrthogonalIdempotents
import Definitions.hex_6e.hex_11.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsMinimalOfOrthogonalBound
import Definitions.hex_74.hex_6f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SchurOnMinimalSubspace
import Definitions.hex_90.hex_74.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StarProjectionCommute
import Definitions.hex_ee.hex_aa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FactorizationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory.D.gk.admitted (stdPoly)
open CompanionTheory.Rg.Fl GlobalTheory.AutomorphicL2Unitary
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgFl

theorem GlobalTheory.CompanionTheory.RgFl.proj_comm_of_star_closed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Set (H →L[ℂ] H)} (hN : ∀ T ∈ N, star T ∈ N) (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (hS : ∀ T ∈ N, ∀ v ∈ S, T v ∈ S) (T : H →L[ℂ] H) (hT : T ∈ N) :
    T * S.starProjection = S.starProjection * T := by sorry
