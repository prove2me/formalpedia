-- Prove2me | Theorems.hex_24.hex_79.Thm_Formalism_MainNotions_BridgeLemma_q_const
-- name    : Formalism.MainNotions.BridgeLemma.q_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:00:30.798209+00:00
-- url     : https://prove2.me/theorems/247935f9-90aa-5ad1-b613-02cad72c1d7d
-- title:
--   Bridge Lemma: q const
-- statement:
--   The Bridge Lemma construction uses the q const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/PairTermsOfFlagRigidity.lean#L149-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/PairTermsOfFlagRigidity.lean#L149-L172

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D)

theorem Formalism.MainNotions.BridgeLemma.q_const {M mx CN CE CG a1 a2 a3 f3 : ℝ} (hM : 32 ≤ M) (hCN : CN ≤ mx) (hCE : CE ≤ mx) (hmx : 0 ≤ mx)
    (hCG : mx + 1 ≤ CG) (h1 : a1 ≤ 1) (_h2 : 0 ≤ a2) (h2' : a2 ≤ 1) (h3' : 0 ≤ a3) (h3 : a3 ≤ 1) (_hf : 0 ≤ f3) (hf' : f3 ≤ 2) :
    2 * (a1 + a2 * Real.exp (CN * M)) + 2 * (f3 * (a3 + Real.exp (CE * M))) ≤ Real.exp (CG * M) := by sorry
