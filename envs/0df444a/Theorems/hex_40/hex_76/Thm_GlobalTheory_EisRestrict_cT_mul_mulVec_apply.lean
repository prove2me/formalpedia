-- Prove2me | Theorems.hex_40.hex_76.Thm_GlobalTheory_EisRestrict_cT_mul_mulVec_apply
-- name    : GlobalTheory.EisRestrict.cT_mul_mulVec_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:49:17.466065+00:00
-- url     : https://prove2.me/theorems/4076468f-63da-5bd7-9c4e-648f8ed61c10
-- title:
--   Eis Restrict: c T mul mul Vec apply
-- statement:
--   The Eis Restrict construction uses the c T mul mul Vec apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedWittFrame.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedWittFrame.lean#L17-L20

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_01.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedWittFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.EisRestrict
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.EisRestrict.cT_mul_mulVec_apply {a : ℕ} (A : Matrix (Fin n) (Fin a) E) (K : Matrix (Fin n) (Fin n) E) (z : Fin n → E)
    (i : Fin a) : ((Formalism.UG.cT (σ : E →+* E) A * K) *ᵥ z) i = hE σ K (fun k => A k i) z := by sorry
