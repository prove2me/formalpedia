-- Prove2me | Theorems.hex_0f.hex_22.Thm_GlobalTheory_UnitLocus_avg_cases
-- name    : GlobalTheory.UnitLocus.avg_cases
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T23:02:01.655172+00:00
-- url     : https://prove2.me/theorems/0f22c241-0e6d-5804-8632-a6268a12744d
-- title:
--   Unit Locus: avg cases
-- statement:
--   The Unit Locus construction uses the avg cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenGeometricPointsRootOfUnityEqUnit.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenGeometricPointsRootOfUnityEqUnit.lean#L37-L42

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenLocusTorsionSectionsHeckeKernel
import Definitions.hex_2b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenGeometricPointsRootOfUnityEqUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.UnitLocus

theorem GlobalTheory.UnitLocus.avg_cases {R : Type} [CommRing R] [IsDomain R] {n : ℕ} {m w : R} (hm : m * n = 1) (hw : w ^ n = 1) :
    (w = 1 → m * ∑ i ∈ Finset.range n, w ^ i = 1) ∧ (w ≠ 1 → m * ∑ i ∈ Finset.range n, w ^ i = 0) := by sorry
