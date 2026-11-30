-- Prove2me | Theorems.hex_1f.hex_5e.Thm_GlobalTheory_RatIsoFrame_zz_eq
-- name    : GlobalTheory.RatIsoFrame.zz_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:11:59.828816+00:00
-- url     : https://prove2.me/theorems/1f5e8422-3e8a-5a7f-a88e-721de9c4b048
-- title:
--   Rat Iso Frame: zz eq
-- statement:
--   The Rat Iso Frame construction uses the zz eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsometryHermFrameUnipotent.lean#L84-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsometryHermFrameUnipotent.lean#L84-L93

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

theorem GlobalTheory.RatIsoFrame.zz_eq (e : Fin r → V) (z z' : V) (hee : ∀ a b, H.B (e a) (e b) = 0)
    (hez : ∀ a, H.B (e a) z = 0) (hx : z' - z ∈ Submodule.span K (Set.range e)) :
    H.B z' z' = H.B z z := by sorry
