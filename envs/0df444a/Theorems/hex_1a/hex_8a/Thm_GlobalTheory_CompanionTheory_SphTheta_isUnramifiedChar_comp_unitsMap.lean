-- Prove2me | Theorems.hex_1a.hex_8a.Thm_GlobalTheory_CompanionTheory_SphTheta_isUnramifiedChar_comp_unitsMap
-- name    : GlobalTheory.CompanionTheory.SphTheta.isUnramifiedChar_comp_unitsMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:18:34.823017+00:00
-- url     : https://prove2.me/theorems/1a8af1b1-c319-59e4-8963-717eb4617e9a
-- title:
--   Sph Theta: is Unramified Char comp units Map
-- statement:
--   The Sph Theta construction uses the is Unramified Char comp units Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsUnramifiedCharCompUnitsMap.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsUnramifiedCharCompUnitsMap.lean#L10-L27

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_92.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnramifiedCharCompUnitsMap
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta

theorem GlobalTheory.CompanionTheory.SphTheta.isUnramifiedChar_comp_unitsMap : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] (c : Eˣ →* ℂˣ), IsUnramifiedChar c → IsUnramifiedChar (c.comp (Units.map (algebraMap F E).toMonoidHom)) := by sorry
