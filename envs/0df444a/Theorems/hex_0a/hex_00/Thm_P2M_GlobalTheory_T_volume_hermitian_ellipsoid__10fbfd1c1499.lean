-- Prove2me | Theorems.hex_0a.hex_00.Thm_P2M_GlobalTheory_T_volume_hermitian_ellipsoid__10fbfd1c1499
-- name    : P2M_GlobalTheory_T_volume_hermitian_ellipsoid__10fbfd1c1499
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:20:56.758758+00:00
-- url     : https://prove2.me/theorems/0a00b0ca-e77d-44b0-be14-422c11c34266
-- title:
--   P2 M Global Theory T volume hermitian ellipsoid  10fbfd1c1499: P2 M Global Theory T volume hermitian ellipsoid  10fbfd1c1499
-- statement:
--   The P2 M Global Theory T volume hermitian ellipsoid  10fbfd1c1499 construction uses the P2 M Global Theory T volume hermitian ellipsoid  10fbfd1c1499 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeHermitianEllipsoidStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeHermitianEllipsoidStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeHermitianEllipsoid
import Mathlib
import Definitions.hex_7d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeHermitianEllipsoidStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_volume_hermitian_ellipsoid__10fbfd1c1499 : ∀ (g : ℕ) (Hm : Matrix (Fin g) (Fin g) ℂ) (r : ℝ), Hm.PosDef → 0 < r → volume {w : Fin g → ℂ | (w ⬝ᵥ Hm.mulVec (star w)).re < r ^ 2} = ENNReal.ofReal (Real.pi ^ g * r ^ (2 * g) / (g.factorial * Hm.det.re)) := by sorry

alias «GlobalTheory».«T».«volume_hermitian_ellipsoid'» := P2M_GlobalTheory_T_volume_hermitian_ellipsoid__10fbfd1c1499
