-- Prove2me | Theorems.hex_3b.hex_64.Thm_GlobalTheory_LocFieldOfDVR_isAdic_map
-- name    : GlobalTheory.LocFieldOfDVR.isAdic_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:32:22.253934+00:00
-- url     : https://prove2.me/theorems/3b64681c-2e22-5ac1-8264-fe60edb58fe5
-- title:
--   Loc Field Of DVR: is Adic map
-- statement:
--   The Loc Field Of DVR construction uses the is Adic map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsNonarchimedeanLocalField.lean#L62-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsNonarchimedeanLocalField.lean#L62-L93

import Mathlib
import Definitions.hex_5a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_db.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsNonarchimedeanLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL GlobalTheory.IndefiniteRowSideFullHecke.FrameCoefficientData GlobalTheory.NonGenericCompare
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LocFieldOfDVR
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology
open scoped WithZero
variable {o F : Type} [CommRing o] [IsDomain o] [IsDiscreteValuationRing o] [Field F] [Algebra o F]
  [IsFractionRing o F]

theorem GlobalTheory.LocFieldOfDVR.isAdic_map {ϖ : o} (hϖ : Irreducible ϖ) :
    letI := valued o F
    IsAdic ((IsLocalRing.maximalIdeal o).map (equivInt o F)) := by sorry
