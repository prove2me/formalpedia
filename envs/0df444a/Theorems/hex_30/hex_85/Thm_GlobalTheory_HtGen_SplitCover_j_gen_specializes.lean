-- Prove2me | Theorems.hex_30.hex_85.Thm_GlobalTheory_HtGen_SplitCover_j_gen_specializes
-- name    : GlobalTheory.HtGen.SplitCover.j_gen_specializes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:23:40.842104+00:00
-- url     : https://prove2.me/theorems/3085305c-280c-51d9-93e0-7740cfab1c62
-- title:
--   Split Cover: j gen specializes
-- statement:
--   The Split Cover construction uses the j gen specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverRefinementExists.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverRefinementExists.lean#L49-L55

import Mathlib
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_c7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteExtensionSplittingTorsionStatement
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverFunctionFieldEmbeddingStatement
import Definitions.hex_ff.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementCoversStatement
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_1b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementExists
import Theorems.hex_13.hex_64.Thm_GlobalTheory_TrueGeo_SmallSec_j_gen_specializes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.HtGen
open Formalism.MainNotions.DIV.Cons (intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HtGen GlobalTheory.HtGen.SplitCover
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.HtGen.SplitCover.j_gen_specializes (V : Cover Y) : V.j (genericPoint V.G) ⤳ genericPoint V.X := by sorry
