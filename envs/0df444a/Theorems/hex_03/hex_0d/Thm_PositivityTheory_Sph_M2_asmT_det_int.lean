-- Prove2me | Theorems.hex_03.hex_0d.Thm_PositivityTheory_Sph_M2_asmT_det_int
-- name    : PositivityTheory.Sph.M2.asmT_det_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:14:45.604086+00:00
-- url     : https://prove2.me/theorems/030d8f98-5582-57dd-8895-12423126022d
-- title:
--   M2: asm T det int
-- statement:
--   The M2 construction uses the asm T det int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/OrdDetUniformizerImageEq.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/OrdDetUniformizerImageEq.lean#L72-L78

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_c5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeConjModularCharacterStatement
import Definitions.hex_c2.hex_56.Def_Development_WeilBound_ThetaLifts_SphericalLattices_OrdDetUniformizerImageEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
open scoped Pointwise
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {c : L →+* L} {m : ℕ}

theorem PositivityTheory.Sph.M2.asmT_det_int {k : GL (Fin m ⊕ Fin m) L} (hk : k ∈ IntGL L m) : (asmT k).det ∈ intL L := by sorry
