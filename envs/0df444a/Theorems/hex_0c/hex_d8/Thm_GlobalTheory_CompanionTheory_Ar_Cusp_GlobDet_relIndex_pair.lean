-- Prove2me | Theorems.hex_0c.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_GlobDet_relIndex_pair
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.GlobDet.relIndex_pair
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:13:47.98216+00:00
-- url     : https://prove2.me/theorems/0cd8b3b6-6f4b-5a06-ba08-2b4cf463a5f9
-- title:
--   Glob Det: rel Index pair
-- statement:
--   The Glob Det construction uses the rel Index pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GlobalIndexFrameLogNorm.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GlobalIndexFrameLogNorm.lean#L12-L28

import Mathlib
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_33.hex_81.Def_ReciprocityTheory_SemistableReduction_SemiDegBB
import Definitions.hex_75.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalIndexFrameLogNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.GlobDet
variable {W : Type} [AddCommGroup W]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.GlobDet.relIndex_pair (Λ : AddSubgroup W) (M a : W →+ W) (hM : Function.Injective M)
    (hc : ∀ x, a (M x) = M (a x)) (h2 : Λ.map a ≤ Λ) (i2 : (Λ.map a).relIndex Λ ≠ 0)
    (h3 : Λ.map (a.comp M) ≤ Λ) (i3 : (Λ.map (a.comp M)).relIndex Λ ≠ 0) :
    Λ.relIndex (Λ.map M) ≠ 0 ∧ (Λ.map M).relIndex Λ ≠ 0 := by sorry
