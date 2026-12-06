-- Prove2me | Theorems.hex_34.hex_18.Thm_GlobalTheory_CurveRootGeometry_FrobFin_isIso_frob_spec
-- name    : GlobalTheory.CurveRootGeometry.FrobFin.isIso_frob_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:08.298493+00:00
-- url     : https://prove2.me/theorems/341833c7-7fa3-56d5-bfda-3c82657068e1
-- title:
--   Frob Fin: is Iso frob spec
-- statement:
--   The Frob Fin construction uses the is Iso frob spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusFiniteIdentityPoints.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusFiniteIdentityPoints.lean#L20-L28

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_8d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusFiniteIdentityPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CurveRootGeometry GlobalTheory.CurveRootGeometry.FrobFin

theorem GlobalTheory.CurveRootGeometry.FrobFin.isIso_frob_spec (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [PerfectField k] [CharP k q]
    (h : (q : Γ(Spec (.of k), ⊤)) = 0) : IsIso (frob (Spec (.of k)) q h) := by sorry
