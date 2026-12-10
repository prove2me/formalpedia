-- Prove2me | Theorems.hex_3e.hex_4d.Thm_GlobalTheory_T_block_ext_mem_twisted_k1
-- name    : GlobalTheory.T.block_ext_mem_twisted_k1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T14:10:35.483805+00:00
-- url     : https://prove2.me/theorems/3e4df856-a7dd-55c2-b21c-5c1d32954e57
-- title:
--   T: block ext mem twisted k1
-- statement:
--   The T construction uses the block ext mem twisted k1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BlockExtMemTwistedK1Statement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BlockExtMemTwistedK1Statement.lean#L11-L12

import Mathlib
import Definitions.hex_99.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockExtMemTwistedK1
import Mathlib
import Definitions.hex_a0.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_XiAtPenultimateEqXiCpl1
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_cc.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTwTopQ
import Definitions.hex_b3.hex_c7.Def_Formalism_LocalToGlobal_Columns_DiagUnitMemAndNormalizesKOne
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetTwist
import Definitions.hex_5e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockExtMemTwistedK1Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.block_ext_mem_twisted_k1 : ∀ {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)), ((qOf P : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2 → ∀ {N n : ℕ} (hN : N = n + 1) (r b c : ℕ), n = r + b → ∀ j : GLint E n P, redGL n P j ∈ HQ (𝓞 E ⧸ P.asIdeal) n r b → extI hN P j ∈ twK1H P N r c := by sorry
