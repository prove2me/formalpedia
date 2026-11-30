-- Prove2me | Theorems.hex_07.hex_76.Thm_PositivityTheory_RgGu_NR_conjProd
-- name    : PositivityTheory.RgGu.NR.conjProd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:32:08.09271+00:00
-- url     : https://prove2.me/theorems/07768d3d-a029-5731-883c-1b19a3782277
-- title:
--   NR: conj Prod
-- statement:
--   The NR construction uses the conj Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/ConjProd.lean#L163-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/ConjProd.lean#L163-L166

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_22.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open scoped TensorProduct
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open ConjProd

theorem PositivityTheory.RgGu.NR.conjProd (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    ConjProd k := by sorry
