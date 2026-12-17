-- Prove2me | Theorems.hex_0a.hex_dc.Thm_GlobalTheory_T_finrank_quotientSubfield_eq_mul_rank_order
-- name    : GlobalTheory.T.finrank_quotientSubfield_eq_mul_rank_order
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:59:31.683279+00:00
-- url     : https://prove2.me/theorems/0adcf5f9-08f0-5be1-b4d1-0211d78774a7
-- title:
--   T: finrank quotient Subfield eq mul rank order
-- statement:
--   The T construction uses the finrank quotient Subfield eq mul rank order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankQuotientSubfieldEqMulRankOrderStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankQuotientSubfieldEqMulRankOrderStatement.lean#L6-L7

import Mathlib
import Definitions.hex_9a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankQuotientSubfieldEqMulRankOrder
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_12.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankQuotientSubfieldEqMulRankOrderStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HSAmp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_quotientSubfield_eq_mul_rank_order : ∀ (k K : Type) [CommRing k] [IsDomain k] [Module.Finite ℤ k] [Field K] [CharZero K] (ι : k →+* K) (D : ℕ) (x : Fin (D + 1) → K), Function.Injective ι → AlgebraicIndependent ℤ (fun j : Fin D => x j.succ / x 0) → Module.finrank (ratF x) K = Module.finrank (Subfield.closure (Set.range ι ∪ Set.range fun j : Fin D => x j.succ / x 0)) K * Module.finrank ℤ k ∧ Function.Injective (MvPolynomial.eval₂Hom ι fun j : Fin D => x j.succ / x 0) := by sorry
