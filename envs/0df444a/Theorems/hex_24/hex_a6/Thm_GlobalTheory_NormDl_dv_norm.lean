-- Prove2me | Theorems.hex_24.hex_a6.Thm_GlobalTheory_NormDl_dv_norm
-- name    : GlobalTheory.NormDl.dv_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:29:41.661443+00:00
-- url     : https://prove2.me/theorems/24a6f651-ccb5-4557-a87e-de73c18c7d16
-- title:
--   Norm Dl: dv norm
-- statement:
--   The Norm Dl construction uses the dv norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLogDerivQExpansionModPrimePowHeckeNorm.lean#L169-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLogDerivQExpansionModPrimePowHeckeNorm.lean#L169-L208

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowHeckeNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue GlobalTheory.ThAdd
open scoped MatrixGroups
open GlobalTheory GlobalTheory.NormDl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ)

theorem GlobalTheory.NormDl.dv_norm {A : ValuationSubring Ω} {n : ℕ} (l : ℕ) [NeZero l] {φ a b : HahnSeries ℚ Ω}
    (ha : Prim A a) (hb : Prim A b) (tφ : subHom ε 1 1 φ = φ) (ta : subHom ε 1 1 a = a) (tb : subHom ε 1 1 b = b)
    (hE : Dv A l n (φ * a * b - (theta 1 a * b - a * theta 1 b))) :
    Dv A l n (hq ε l φ * (∏ j ∈ Finset.range l, subHom ε (j : ℕ) l a) * (∏ j ∈ Finset.range l, subHom ε (j : ℕ) l b) -
      (theta 1 (∏ j ∈ Finset.range l, subHom ε (j : ℕ) l a) * (∏ j ∈ Finset.range l, subHom ε (j : ℕ) l b) -
        (∏ j ∈ Finset.range l, subHom ε (j : ℕ) l a) * theta 1 (∏ j ∈ Finset.range l, subHom ε (j : ℕ) l b))) := by sorry
