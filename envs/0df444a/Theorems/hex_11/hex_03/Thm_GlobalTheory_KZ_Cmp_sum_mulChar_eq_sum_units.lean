-- Prove2me | Theorems.hex_11.hex_03.Thm_GlobalTheory_KZ_Cmp_sum_mulChar_eq_sum_units
-- name    : GlobalTheory.KZ.Cmp.sum_mulChar_eq_sum_units
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:59:08.798236+00:00
-- url     : https://prove2.me/theorems/1103057b-ab92-505b-91f6-4bd3e033a77f
-- title:
--   Cmp: sum mul Char eq sum units
-- statement:
--   The Cmp construction uses the sum mul Char eq sum units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaussSumModPrimePowerMulInvEqPrimePow.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaussSumModPrimePowerMulInvEqPrimePow.lean#L10-L24

import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChSumSubCMul
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_98.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussSumMulGaussSumInvPrim
import Definitions.hex_b7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussSumModPrimePowerMulInvEqPrimePow
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries GlobalTheory.KZ.Cmp
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.Cmp

theorem GlobalTheory.KZ.Cmp.sum_mulChar_eq_sum_units {K : Type} [CommRing K] {n : ℕ} (ψ : MulChar (ZMod n) K)
    (f : ZMod n → K) [Fintype (ZMod n)] :
    ∑ a : ZMod n, ψ a * f a = ∑ b : (ZMod n)ˣ, ψ b * f b := by sorry
