-- Prove2me | Theorems.hex_26.hex_94.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_unitary_mat
-- name    : Formalism.L2.KerInert.ThetaInverseLemmas.unitary_mat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:22:28.84418+00:00
-- url     : https://prove2.me/theorems/2694929f-45fa-5f8b-aab2-c55e28d6da39
-- title:
--   Theta Inverse Lemmas: unitary mat
-- statement:
--   The Theta Inverse Lemmas construction uses the unitary mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/UnitSubstOfLoc.lean#L229-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/UnitSubstOfLoc.lean#L229-L235

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.KerInert.ThetaInverseLemmas
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA IntegralOrthonormalChange
open scoped Matrix
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])

theorem Formalism.L2.KerInert.ThetaInverseLemmas.unitary_mat {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [CommRing F] (σ : F →+* F)
    (A G : Matrix n n F) (h : ∀ i j, ∑ m, ∑ k, A i m * G m k * σ (A j k) = if i = j then 1 else 0) :
    A * G * (A.map σ)ᵀ = 1 := by sorry
