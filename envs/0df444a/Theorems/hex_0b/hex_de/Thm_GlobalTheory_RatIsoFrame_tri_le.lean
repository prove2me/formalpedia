-- Prove2me | Theorems.hex_0b.hex_de.Thm_GlobalTheory_RatIsoFrame_tri_le
-- name    : GlobalTheory.RatIsoFrame.tri_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:12:05.321553+00:00
-- url     : https://prove2.me/theorems/0bded0ae-16fb-51b2-bf8f-66ce54c509bc
-- title:
--   Rat Iso Frame: tri le
-- statement:
--   The Rat Iso Frame construction uses the tri le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsometryHermFrameUnipotent.lean#L228-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsometryHermFrameUnipotent.lean#L228-L237

import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryHermFrameUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open scoped BigOperators
open GlobalTheory GlobalTheory.RatIsoFrame
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  (H : Formalism.HermitianLatticeCounting.S6.HermSpace K V) {r : ℕ}

theorem GlobalTheory.RatIsoFrame.tri_le (e : Fin r → V) (T : V →ₗ[K] V) (a : Fin r)
    (h : ∀ b < a, T (e b) - e b ∈ Submodule.span K (e '' {c | c < b})) :
    Submodule.span K (e '' {b | b < a}) ≤ (Submodule.span K (e '' {b | b < a})).comap T := by sorry
