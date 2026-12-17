-- Prove2me | Theorems.hex_18.hex_8c.Thm_GlobalTheory_HtGen_Crit_asIdeal_p_j
-- name    : GlobalTheory.HtGen.Crit.asIdeal_p_j
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:32:27.970729+00:00
-- url     : https://prove2.me/theorems/188cdfb0-ba34-5086-b48f-5f2cd520a036
-- title:
--   Crit: as Ideal p j
-- statement:
--   The Crit construction uses the as Ideal p j property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefOverOfGenerated.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefOverOfGenerated.lean#L23-L28

import Mathlib
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_3a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModelFunctionFieldCompatibility
import Definitions.hex_9c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsomOfInducedHermitianBundles
import Definitions.hex_1c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularSectionOpenCoverStatement
import Definitions.hex_4f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointClosureExtensionStatement
import Definitions.hex_6c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointPlaceConditionStatement
import Definitions.hex_cb.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOverOfGenerated
import Theorems.hex_93.hex_17.Thm_GlobalTheory_TrueGeo_SmallSec_asIdeal_p_j

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.HtGen
open Formalism.MainNotions.DIV.Cons (intO)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtGen GlobalTheory.HtGen.Crit
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.HtGen.Crit.asIdeal_p_j (V : Cover Y) (y : V.G) : (V.p (V.j y)).asIdeal = ⊥ := by sorry
