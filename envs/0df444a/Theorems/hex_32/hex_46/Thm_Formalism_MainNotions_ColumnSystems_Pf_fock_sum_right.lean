-- Prove2me | Theorems.hex_32.hex_46.Thm_Formalism_MainNotions_ColumnSystems_Pf_fock_sum_right
-- name    : Formalism.MainNotions.ColumnSystems.Pf.fock_sum_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:06:25.09166+00:00
-- url     : https://prove2.me/theorems/3246c504-a6ce-537e-8b3b-abedb2ccb542
-- title:
--   Pf: fock sum right
-- statement:
--   The Pf construction uses the fock sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockSupported.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockSupported.lean#L30-L34

import Definitions.hex_ef.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FtFockZeroLeft
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] {σ : Type}

theorem Formalism.MainNotions.ColumnSystems.Pf.fock_sum_right {ι : Type} (s : Finset ι) (F : MvPolynomial σ K) (g : ι → MvPolynomial σ K) :
    fock F (∑ i ∈ s, g i) = ∑ i ∈ s, fock F (g i) := by sorry
