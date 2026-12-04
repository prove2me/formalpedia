-- Prove2me | Theorems.hex_47.hex_ab.Thm_GlobalTheory_HodgeFin_finiteType_sec
-- name    : GlobalTheory.HodgeFin.finiteType_sec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:25:50.928453+00:00
-- url     : https://prove2.me/theorems/47ab932e-7a6b-5d33-8ee5-30a6d6daf722
-- title:
--   Hodge Fin: finite Type sec
-- statement:
--   The Hodge Fin construction uses the finite Type sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsFiniteQCOmega.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsFiniteQCOmega.lean#L17-L24

import Mathlib
import Definitions.hex_8e.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_InstFintypeHodgeBidegree
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Definitions.hex_dd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsFiniteQCOmega
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Module ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeFin
open GlobalTheory.CechDR GlobalTheory.QCoh
variable {k : Type} [Field k] {X : Scheme.{0}} (s : X ⟶ Sp k)

theorem GlobalTheory.HodgeFin.finiteType_sec [LocallyOfFiniteType s] {U : X.Opens} (hU : IsAffineOpen U) :
    Algebra.FiniteType k (Sec s U) := by sorry
