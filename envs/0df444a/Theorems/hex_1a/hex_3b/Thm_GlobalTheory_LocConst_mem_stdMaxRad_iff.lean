-- Prove2me | Theorems.hex_1a.hex_3b.Thm_GlobalTheory_LocConst_mem_stdMaxRad_iff
-- name    : GlobalTheory.LocConst.mem_stdMaxRad_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:16:40.833942+00:00
-- url     : https://prove2.me/theorems/1a3b20c2-c547-5fa1-8082-194dc6380ab4
-- title:
--   Loc Const: mem std Max Rad iff
-- statement:
--   The Loc Const construction uses the mem std Max Rad iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypeIdempotentUnipotentIntegralVanishSplitPlace.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypeIdempotentUnipotentIntegralVanishSplitPlace.lean#L35-L43

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_be.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentConstantTermVanishStatement
import Definitions.hex_fa.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsParabolicIsotropicFlagStabilizerSplitPlaceStatement
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_d3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentUnipotentIntegralVanishSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
open MeasureTheory IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp GlobalTheory.Orb
open GlobalTheory.AutomorphicL2Unitary (starFn)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH)
open GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocConst
open GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic ValuativeRel

theorem GlobalTheory.LocConst.mem_stdMaxRad_iff {R : Type} [CommRing R] {a b r : ℕ} (h : a + b = r) {g : GL (Fin r) R} :
    g ∈ stdMaxRad R h ↔ g ∈ GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors.radical R r a := by sorry
