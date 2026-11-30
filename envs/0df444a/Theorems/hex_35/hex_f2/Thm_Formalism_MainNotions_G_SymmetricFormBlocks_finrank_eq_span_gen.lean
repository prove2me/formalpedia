-- Prove2me | Theorems.hex_35.hex_f2.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_finrank_eq_span_gen
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.finrank_eq_span_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:10:00.958354+00:00
-- url     : https://prove2.me/theorems/35f2aca1-7e25-5de9-8327-10ab72e36764
-- title:
--   Symmetric Form Blocks: finrank eq span gen
-- statement:
--   The Symmetric Form Blocks construction uses the finrank eq span gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/FinrankEqSpanGen.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/FinrankEqSpanGen.lean#L48-L52

import Definitions.hex_3a.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundOfDualFamilies
import Definitions.hex_5a.hex_0f.Def_Lemmata_GeneralBFactLeftTerForm_Imports
import Definitions.hex_f0.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankEqSpanGen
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.CountingStatementReduction
variable {R K V : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

theorem Formalism.MainNotions.G.SymmetricFormBlocks.finrank_eq_span_gen (M : Submodule R V) :
    Module.finrank R M = Module.finrank K (Submodule.span K (M : Set V)) := by sorry
