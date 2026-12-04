-- Prove2me | Theorems.hex_1c.hex_68.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZonalExists_mem_cosetsIn_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists.mem_cosetsIn_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:06:30.141972+00:00
-- url     : https://prove2.me/theorems/1c68a61c-0941-534d-903f-9ebe15dcdcba
-- title:
--   Zonal Exists: mem cosets In iff
-- statement:
--   The Zonal Exists construction uses the mem cosets In iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsZonalSphericalFunctionUnramifiedUnitary.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsZonalSphericalFunctionUnramifiedUnitary.lean#L19-L22

import Mathlib
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsZonalSphericalFunctionUnramifiedUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG (IsUnramInv GU KU Hecke dosetInd)
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists
open Formalism.UG
variable {G : Type} [Group G] {K : Subgroup G}

theorem GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists.mem_cosetsIn_iff (x : G ⧸ K) (t : G) :
    x ∈ cosetsIn K t ↔ x.out ∈ DoubleCoset.doubleCoset t (K : Set G) K := by sorry
