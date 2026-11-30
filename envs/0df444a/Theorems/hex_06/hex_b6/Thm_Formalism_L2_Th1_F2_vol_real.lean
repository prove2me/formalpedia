-- Prove2me | Theorems.hex_06.hex_b6.Thm_Formalism_L2_Th1_F2_vol_real
-- name    : Formalism.L2.Th1.F2.vol_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:16:14.529729+00:00
-- url     : https://prove2.me/theorems/06b6a4d0-c66a-4632-b2f0-7248362ac0ff
-- title:
--   F2: vol real
-- statement:
--   The F2 construction uses the vol real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/DensityIntegrableFundDomain.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/DensityIntegrableFundDomain.lean#L60-L63

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_cc.hex_11.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_DensityIntegrableFundDomain
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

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

theorem Formalism.L2.Th1.F2.vol_real (L : PeriodPair) (Fd : Set ℂ) (h : IsAddFundamentalDomain L.lattice.toAddSubgroup Fd volume) :
    (volume : Measure ℂ).real Fd = F.area L := by sorry
