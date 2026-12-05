-- Prove2me | Theorems.hex_12.hex_af.Thm_GlobalTheory_CompanionTheory_CMDelta_bDel
-- name    : GlobalTheory.CompanionTheory.CMDelta.bDel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:23:46.194487+00:00
-- url     : https://prove2.me/theorems/12afd360-df4d-5546-abbb-d07149811362
-- title:
--   CMDelta: b Del
-- statement:
--   The CMDelta construction uses the b Del property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFinIdele.lean#L126-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFinIdele.lean#L126-L215

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_b0.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinIdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GroundTheory.Global GroundTheory.Global.AdeleBaseChange GroundTheory.Global.SemiLocal
open scoped TensorProduct NumberField.AdeleRing WithZero
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMDelta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.CompanionTheory.CMDelta.bDel : PositivityTheory.RgEis.So.BDel := by sorry
