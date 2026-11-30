-- Prove2me | Theorems.hex_20.hex_c8.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_kap0A_nonneg_of_hiFacts
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.kap0A_nonneg_of_hiFacts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:58:30.909577+00:00
-- url     : https://prove2.me/theorems/20c898f4-b148-47ad-8f99-927ff64df4f5
-- title:
--   Symmetric Form Blocks: kap0 A nonneg of hi Facts
-- statement:
--   The Symmetric Form Blocks construction uses the kap0 A nonneg of hi Facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/KappaZeroNonneg.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/KappaZeroNonneg.lean#L65-L69

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
import Definitions.hex_3a.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_KappaZeroNonneg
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.kap0A_nonneg_of_hiFacts (hF : HIFacts C0 X) : 0 ≤ kappaZeroExponent X.p X.L.a X.Nt X.r := by sorry
