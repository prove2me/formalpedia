-- Prove2me | Theorems.hex_0f.hex_e2.Thm_Formalism_L2_Th1_F2_fd0
-- name    : Formalism.L2.Th1.F2.fd0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:58:21.668098+00:00
-- url     : https://prove2.me/theorems/0fe2a210-3951-5d80-94ad-e2a6f774d270
-- title:
--   F2: fd0
-- statement:
--   The F2 construction uses the fd0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/DensityIntegrableFundDomain.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/DensityIntegrableFundDomain.lean#L54-L58

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_cc.hex_11.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_DensityIntegrableFundDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Pointwise
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions

theorem Formalism.L2.Th1.F2.fd0 (L : PeriodPair) :
    IsAddFundamentalDomain L.lattice.toAddSubgroup (ZSpan.fundamentalDomain L.basis) volume := by sorry
