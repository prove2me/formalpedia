-- Prove2me | Theorems.hex_06.hex_f3.Thm_Formalism_MainNotions_BridgeLemma_family_decay_q_form_of_decay
-- name    : Formalism.MainNotions.BridgeLemma.family_decay_q_form_of_decay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:48:41.904631+00:00
-- url     : https://prove2.me/theorems/06f3bbad-fa9f-5144-bc66-4ea38789c1b5
-- title:
--   Bridge Lemma: family decay q form of decay
-- statement:
--   The Bridge Lemma construction uses the family decay q form of decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/TraceConjMulEqHilbertSchmidt.lean#L521-L523
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/TraceConjMulEqHilbertSchmidt.lean#L521-L523

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData

theorem Formalism.MainNotions.BridgeLemma.family_decay_q_form_of_decay {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h : FamilyDiscreteSeriesDecay Fm) : FamilyDecayMinusSigns Fm := by sorry
