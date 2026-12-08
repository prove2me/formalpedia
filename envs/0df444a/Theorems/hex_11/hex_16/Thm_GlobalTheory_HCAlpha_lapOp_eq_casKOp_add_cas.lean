-- Prove2me | Theorems.hex_11.hex_16.Thm_GlobalTheory_HCAlpha_lapOp_eq_casKOp_add_cas
-- name    : GlobalTheory.HCAlpha.lapOp_eq_casKOp_add_cas
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:02:58.643463+00:00
-- url     : https://prove2.me/theorems/11161e1c-1556-5762-8736-a7a1ac96be82
-- title:
--   HCAlpha: lap Op eq cas KOp add cas
-- statement:
--   The HCAlpha construction uses the lap Op eq cas KOp add cas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftInvariantLaplacianEqCasimirDecomposition.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftInvariantLaplacianEqCasimirDecomposition.lean#L67-L76

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_ad.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInvariantLaplacianEqCasimirDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.HCAlpha

theorem GlobalTheory.HCAlpha.lapOp_eq_casKOp_add_cas (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) :
    lapOp E a = (2 : ℂ) • casKOp E a + ∑ τ : E →+* ℂ, (4 : ℂ) • Formalism.REAL.Cas (Eop (a := a) τ) := by sorry
