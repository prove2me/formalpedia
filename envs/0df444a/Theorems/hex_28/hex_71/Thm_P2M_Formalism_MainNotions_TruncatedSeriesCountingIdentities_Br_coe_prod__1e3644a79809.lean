-- Prove2me | Theorems.hex_28.hex_71.Thm_P2M_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_coe_prod__1e3644a79809
-- name    : P2M_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_coe_prod__1e3644a79809
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:22:28.980167+00:00
-- url     : https://prove2.me/theorems/2871d27a-94a4-58b6-b46a-321eec663f44
-- title:
--   P2 M Formalism Main Notions Truncated Series Counting Identities Br coe prod  1e3644a79809: P2 M Formalism Main Notions Truncated Series Counting Identities Br coe prod  1e3644a79809
-- statement:
--   The P2 M Formalism Main Notions Truncated Series Counting Identities Br coe prod  1e3644a79809 construction uses the P2 M Formalism Main Notions Truncated Series Counting Identities Br coe prod  1e3644a79809 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EndomorphismIndexBound.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EndomorphismIndexBound.lean#L77-L81

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_39.hex_4d.Def_Formalism_CharacterColumnKernels_Assemble
import Definitions.hex_e3.hex_b4.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CongMem
import Definitions.hex_4d.hex_3b.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelsOfBlockChiCOfBlockChiOne
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_a6.hex_23.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_IsUnitDetOfConst
import Definitions.hex_5f.hex_87.Def_Formalism_CharacterColumnKernels_StatLowestInZ
import Definitions.hex_10.hex_ba.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelLengthBound
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_c4.hex_21.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SumIteLe
import Definitions.hex_5e.hex_ea.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SplitFibre
import Definitions.hex_8f.hex_81.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SpacedProductLowerBound
import Definitions.hex_04.hex_30.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_IdemNormalForm
import Mathlib
import Definitions.hex_15.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SmulEqZeroIffCrit
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module IsDiscreteValuationRing Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.TruncatedSeriesCountingIdentities
open Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br
variable {O : Type*} [CommRing O] [IsDomain O] {X : Type*} [Fintype X] [DecidableEq X]
  (T : Subalgebra O (X → O))

theorem P2M_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_coe_prod__1e3644a79809 {ι : Type*} (s : Finset ι) (h : ι → T) (z : X) :
    ((∏ y ∈ s, h y : T) : X → O) z = ∏ y ∈ s, ((h y : T) : X → O) z := by sorry

alias «Formalism».«MainNotions».«TruncatedSeriesCountingIdentities».«Br».«coe_prod'» := P2M_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_coe_prod__1e3644a79809
