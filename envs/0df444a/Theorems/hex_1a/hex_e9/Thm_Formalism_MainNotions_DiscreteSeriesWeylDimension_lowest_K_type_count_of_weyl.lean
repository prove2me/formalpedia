-- Prove2me | Theorems.hex_1a.hex_e9.Thm_Formalism_MainNotions_DiscreteSeriesWeylDimension_lowest_K_type_count_of_weyl
-- name    : Formalism.MainNotions.DiscreteSeriesWeylDimension.lowest_K_type_count_of_weyl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:48:22.351354+00:00
-- url     : https://prove2.me/theorems/1ae9d5ad-7c1b-593d-a8af-290dcbf1a9a3
-- title:
--   Discrete Series Weyl Dimension: lowest K type count of weyl
-- statement:
--   The Discrete Series Weyl Dimension construction uses the lowest K type count of weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DiscreteSeriesWeylDimension.lean#L191-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DiscreteSeriesWeylDimension.lean#L191-L214

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_51.hex_b9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLx
import Mathlib
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset
open scoped Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DiscreteSeriesWeylDimension
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.DiscreteSeriesWeylDimension.lowest_K_type_count_of_weyl (D : D7) (hW : WeylForK) (hM : LowKMultOne) : StandardLattice.FamilyMassLastLine D := by sorry
