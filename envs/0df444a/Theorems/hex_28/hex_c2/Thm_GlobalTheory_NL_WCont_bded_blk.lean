-- Prove2me | Theorems.hex_28.hex_c2.Thm_GlobalTheory_NL_WCont_bded_blk
-- name    : GlobalTheory.NL.WCont.bded_blk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:34:26.266295+00:00
-- url     : https://prove2.me/theorems/28c2d691-c57c-52b8-81ed-f407b91d911b
-- title:
--   WCont: bded blk
-- statement:
--   The WCont construction uses the bded blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCocycleSolutionConv.lean#L228-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCocycleSolutionConv.lean#L228-L234

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_33.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCocycleSolutionConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WCont
open GlobalTheory.HWL.InvCont GlobalTheory.Cyc.Cont GlobalTheory.Cyc.InvBasis
variable {l : ℕ} [hl : Fact l.Prime] {LL : FinExt l}

theorem GlobalTheory.NL.WCont.bded_blk {κ : Type} (A : Matrix κ κ (↥LL.1)⟦X⟧) (u : κ → (↥LL.1)⟦X⟧) (hA : ∀ i j, Bded (A i j))
    (hu : ∀ i, Bded (u i)) (a c : κ ⊕ Unit) : Bded (blk A u a c) := by sorry
