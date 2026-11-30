-- Prove2me | Theorems.hex_08.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_frameDet_map
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.frameDet_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:13:46.914954+00:00
-- url     : https://prove2.me/theorems/0836cfbf-b673-40dd-ba93-a9a330f9ec61
-- title:
--   Ddd Triv: frame Det map
-- statement:
--   The Ddd Triv construction uses the frame Det map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLineLatticeTrivialMod.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLineLatticeTrivialMod.lean#L80-L87

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
variable {Ω : Type} [Field Ω]
variable {p q : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.frameDet_map {R : Subring Ω} (J : Matrix (Fin (p + q)) (Fin p) R) (T : Matrix (Fin (p + q)) (Fin q) R) :
    frameDet (J.map R.subtype) (T.map R.subtype) =
      ((fromCols (J.submatrix finSumFinEquiv id) (T.submatrix finSumFinEquiv id)).det : R) := by sorry
