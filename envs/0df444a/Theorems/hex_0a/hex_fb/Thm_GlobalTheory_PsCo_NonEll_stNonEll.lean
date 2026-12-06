-- Prove2me | Theorems.hex_0a.hex_fb.Thm_GlobalTheory_PsCo_NonEll_stNonEll
-- name    : GlobalTheory.PsCo.NonEll.stNonEll
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:41:53.751301+00:00
-- url     : https://prove2.me/theorems/0afb0af9-2288-5f9c-b62e-ffcdb5a6e0b7
-- title:
--   Non Ell: st Non Ell
-- statement:
--   The Non Ell construction uses the st Non Ell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactCentOfConj.lean#L39-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactCentOfConj.lean#L39-L57

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactCentOfMemKG
import Definitions.hex_b0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagBlockNormContInv
import Definitions.hex_a5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPseudoUnitaryOffDiagNormSublevel
import Definitions.hex_74.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact
import Definitions.hex_64.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactCentOfConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory.Orb
open Formalism.REAL (UJ KG toM)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.NonEll

theorem GlobalTheory.PsCo.NonEll.stNonEll : GlobalTheory.PsCo.Pc1.StNonEll := by sorry
