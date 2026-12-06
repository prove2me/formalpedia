-- Prove2me | Theorems.hex_3e.hex_d3.Thm_GlobalTheory_EisRestrictSplit_mulVec_eq_hE
-- name    : GlobalTheory.EisRestrictSplit.mulVec_eq_hE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:26.369706+00:00
-- url     : https://prove2.me/theorems/3ed395d7-d7ea-52b1-a33b-22c760c1f4fe
-- title:
--   Eis Restrict Split: mul Vec eq h E
-- statement:
--   The Eis Restrict Split construction uses the mul Vec eq h E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLatticeSplit.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLatticeSplit.lean#L20-L26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_cb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSplit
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
open GlobalTheory GlobalTheory.EisRestrictSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E)
omit [NumberField F] [NumberField E]

theorem GlobalTheory.EisRestrictSplit.mulVec_eq_hE {k : ℕ} (M : Matrix (Fin n) (Fin k) E) (z : Fin n → E) (i : Fin k) :
    ((Formalism.UG.cT (σ : E →+* E) M * J) *ᵥ z) i = hE σ J (fun a => M a i) z := by sorry
