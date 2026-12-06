-- Prove2me | Theorems.hex_11.hex_40.Thm_GlobalTheory_TrUnitLat_gramOne_herm_nd
-- name    : GlobalTheory.TrUnitLat.gramOne_herm_nd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:43:28.038716+00:00
-- url     : https://prove2.me/theorems/114009dc-b1d9-5451-82d3-d122c4e6be9f
-- title:
--   Tr Unit Lat: gram One herm nd
-- statement:
--   The Tr Unit Lat construction uses the gram One herm nd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TraceFormGramPowerBasisHermitianNondegenerate.lean#L12-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TraceFormGramPowerBasisHermitianNondegenerate.lean#L12-L50

import Mathlib
import Definitions.hex_93.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoordEquivApply
import Definitions.hex_bf.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StarStarOfInvol
import Definitions.hex_1c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceFormGramPowerBasisHermitianNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open GlobalTheory GlobalTheory.TrUnitLat

theorem GlobalTheory.TrUnitLat.gramOne_herm_nd : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r : ℕ) (P : PPol σ r), IsHermND σ (GlobalTheory.TrUnitLat.gramOne P) := by sorry
