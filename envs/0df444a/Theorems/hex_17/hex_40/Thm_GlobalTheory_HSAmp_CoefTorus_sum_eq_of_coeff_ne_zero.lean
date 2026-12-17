-- Prove2me | Theorems.hex_17.hex_40.Thm_GlobalTheory_HSAmp_CoefTorus_sum_eq_of_coeff_ne_zero
-- name    : GlobalTheory.HSAmp.CoefTorus.sum_eq_of_coeff_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:58:11.017435+00:00
-- url     : https://prove2.me/theorems/174008b8-d776-5ff2-a9e3-160f908d20e9
-- title:
--   Coef Torus: sum eq of coeff ne zero
-- statement:
--   The Coef Torus construction uses the sum eq of coeff ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsCoeffLeOfHomogeneousTorusBound.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsCoeffLeOfHomogeneousTorusBound.lean#L6-L9

import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_b6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsCoeffLeOfHomogeneousTorusBound
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.CoefTorus

theorem GlobalTheory.HSAmp.CoefTorus.sum_eq_of_coeff_ne_zero {n q : ℕ} {T : MvPolynomial (Fin n) ℤ} (hT : T.IsHomogeneous q)
    {d : Fin n →₀ ℕ} (hd : coeff d T ≠ 0) : ∑ i, d i = q := by sorry
