-- Prove2me | Theorems.hex_3b.hex_43.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sigPar_anti
-- name    : Formalism.MainNotions.DIV.Proofs.HHParts.sigPar_anti
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:23:37.522272+00:00
-- url     : https://prove2.me/theorems/3b431fd8-4ad3-4639-98c2-f1218bc649f2
-- title:
--   HHParts: sig Par anti
-- statement:
--   The HHParts construction uses the sig Par anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean#L640-L652
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean#L640-L652

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}

theorem Formalism.MainNotions.DIV.Proofs.HHParts.sigPar_anti (τ : D.what₂.Tau) (i : ℕ) :
    ∀ d : ℕ, i + d < D.R.k - 1 + D.R.m →
      (((Formalism.BasicNotions.DV.sigPar D τ (i + d) : ℚ) : ℝ)) + d ≤ ((Formalism.BasicNotions.DV.sigPar D τ i : ℚ) : ℝ) := by sorry
