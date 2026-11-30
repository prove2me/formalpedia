-- Prove2me | Theorems.hex_42.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Adapted_isUnit_det_of_red
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.isUnit_det_of_red
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:32:26.703875+00:00
-- url     : https://prove2.me/theorems/42f2a129-174a-419b-b5c8-1ada98933efa
-- title:
--   Adapted: is Unit det of red
-- statement:
--   The Adapted construction uses the is Unit det of red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagBasisChangeIntegral.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagBasisChangeIntegral.lean#L74-L79

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_ff.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBasisChangeIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
open IsLocalRing
variable {K : Type} [Field K] (R : Subring K) [IsLocalRing R]

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.isUnit_det_of_red {r : ℕ} (v : Fin r → Fin r → R)
    (h : LinearIndependent (ResidueField R) (fun a i => residue R (v a i))) :
    IsUnit (Matrix.of (fun i a => v a i)).det := by sorry
