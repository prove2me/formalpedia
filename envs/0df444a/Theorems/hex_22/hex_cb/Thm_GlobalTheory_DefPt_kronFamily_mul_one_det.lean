-- Prove2me | Theorems.hex_22.hex_cb.Thm_GlobalTheory_DefPt_kronFamily_mul_one_det
-- name    : GlobalTheory.DefPt.kronFamily_mul_one_det
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:26:29.285228+00:00
-- url     : https://prove2.me/theorems/22cb7e92-51c2-57e0-831e-a9a80277c668
-- title:
--   Def Pt: kron Family mul one det
-- statement:
--   The Def Pt construction uses the kron Family mul one det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KroneckerProductFamilyMulOneDet.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KroneckerProductFamilyMulOneDet.lean#L70-L76

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_4c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KroneckerProductFamilyMulOneDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DefPt
open scoped Matrix

theorem GlobalTheory.DefPt.kronFamily_mul_one_det :
    ∀ (T : Type) [Fintype T] [DecidableEq T] (J : T → Type) [∀ t, Fintype (J t)] [∀ t, DecidableEq (J t)]
      (R : Type) [CommRing R] (M M' : ∀ t, Matrix (J t) (J t) R),
      kron M * kron M' = kron (fun t => M t * M' t) ∧
      kron (fun t => (1 : Matrix (J t) (J t) R)) = 1 ∧
      (kron M).det = ∏ t, (M t).det ^ (∏ s ∈ Finset.univ.erase t, Fintype.card (J s)) := by sorry
