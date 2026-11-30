-- Prove2me | Theorems.hex_30.hex_a6.Thm_GlobalTheory_BruhatRep_mx_nh
-- name    : GlobalTheory.BruhatRep.mx_nh
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T11:03:25.051289+00:00
-- url     : https://prove2.me/theorems/30a6b4ee-e673-464a-a931-d75485dde857
-- title:
--   Bruhat Rep: mx nh
-- statement:
--   The Bruhat Rep construction uses the mx nh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/Sl2PresentationRelations.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/Sl2PresentationRelations.lean#L76-L78

import Mathlib
import Definitions.hex_6c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStableGauss
import Definitions.hex_84.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Sl2PresentationRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR GlobalTheory.JR.WeilQuad Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.BruhatRep
variable {K : Type} [Field K]
variable {M : Type} [Monoid M]
variable (n : K → M) (m : Kˣ → M) (t : M)

theorem GlobalTheory.BruhatRep.mx_nh (hmn : ∀ s z, m s * n z = n ((s : K) ^ 2 * z) * m s) {x : K} (hx : x ≠ 0) (z : K) (X : M) :
    X * mx m x * n z = X * n (x ^ 2 * z) * mx m x := by sorry
