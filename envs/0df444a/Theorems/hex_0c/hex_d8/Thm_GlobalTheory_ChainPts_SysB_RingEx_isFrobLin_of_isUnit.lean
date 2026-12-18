-- Prove2me | Theorems.hex_0c.hex_d8.Thm_GlobalTheory_ChainPts_SysB_RingEx_isFrobLin_of_isUnit
-- name    : GlobalTheory.ChainPts.SysB.RingEx.isFrobLin_of_isUnit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:50:13.282067+00:00
-- url     : https://prove2.me/theorems/0cd80c2a-9f36-51ac-ad1d-cc08f52e1e70
-- title:
--   Ring Ex: is Frob Lin of is Unit
-- statement:
--   The Ring Ex construction uses the is Frob Lin of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyRChainOfIsUnit.lean#L89-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyRChainOfIsUnit.lean#L89-L97

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
import Definitions.hex_90.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCycPerfd
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDualAndRangeDualMapBaseChange
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyRChainOfIsUnit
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
open CategoryTheory TensorProduct
open scoped Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingEx
open GlobalTheory.PDivGroup GlobalTheory.RingChain GlobalTheory.PerfdLat GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published

theorem GlobalTheory.ChainPts.SysB.RingEx.isFrobLin_of_isUnit {A : Type} [CommRing A] {p : ℕ} (hp : IsUnit (p : A)) (q : ℕ) {M N : Type} [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] [Subsingleton N] (ψ : M →+ N) : IsFrobLin A p q ψ := by sorry
