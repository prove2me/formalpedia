-- Prove2me | Theorems.hex_45.hex_ff.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_zsmul_eq
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.zsmul_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:08:12.686252+00:00
-- url     : https://prove2.me/theorems/45ff27bc-1678-5cc4-849d-9df7fab07b94
-- title:
--   Symmetric Form Blocks: zsmul eq
-- statement:
--   The Symmetric Form Blocks construction uses the zsmul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/GoodCountMem.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/GoodCountMem.lean#L78-L79

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
import Definitions.hex_3c.hex_93.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FockBlocks
import Definitions.hex_40.hex_9b.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_FinalLL
import Definitions.hex_fc.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_GoodCountMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.GM Formalism.GM.M Formalism.GM.ProjS
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.zsmul_eq (c : ℤ_[p]) (u : MvPolynomial (M.BVar N r G.T.t) ℚ_[p]) : c • u = (c : ℚ_[p]) • u := by sorry
