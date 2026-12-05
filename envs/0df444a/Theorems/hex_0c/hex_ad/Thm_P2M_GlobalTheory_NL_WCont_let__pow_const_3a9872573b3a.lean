-- Prove2me | Theorems.hex_0c.hex_ad.Thm_P2M_GlobalTheory_NL_WCont_let__pow_const_3a9872573b3a
-- name    : P2M_GlobalTheory_NL_WCont_let__pow_const_3a9872573b3a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:17.640202+00:00
-- url     : https://prove2.me/theorems/0cadad5a-47b7-5fb2-a29a-af1f358abf24
-- title:
--   P2 M Global Theory NL WCont let  pow const 3a9872573b3a: P2 M Global Theory NL WCont let  pow const 3a9872573b3a
-- statement:
--   The P2 M Global Theory NL WCont let  pow const 3a9872573b3a construction uses the P2 M Global Theory NL WCont let  pow const 3a9872573b3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCocycleSolutionConv.lean#L324-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCocycleSolutionConv.lean#L324-L328

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_33.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCocycleSolutionConv
import Theorems.hex_d6.hex_eb.Thm_P2M_GlobalTheory_NL_CycRing_let__pow_const_48c10b46a0f3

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

theorem P2M_GlobalTheory_NL_WCont_let__pow_const_3a9872573b3a {O : Type} [CommRing O] {n : ℕ} (φ : O⟦X⟧ →ₐ[O] O⟦X⟧) (q : O⟦X⟧) (j : ℕ) :
    (letφ (n := n) φ ^ j) (fun _ => q) = fun _ => (φ ^ j) q := by sorry

alias «GlobalTheory».«NL».«WCont».«letφ_pow_const» := P2M_GlobalTheory_NL_WCont_let__pow_const_3a9872573b3a
