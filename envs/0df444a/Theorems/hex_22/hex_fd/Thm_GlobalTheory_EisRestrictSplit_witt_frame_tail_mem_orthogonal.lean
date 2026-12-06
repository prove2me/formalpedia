-- Prove2me | Theorems.hex_22.hex_fd.Thm_GlobalTheory_EisRestrictSplit_witt_frame_tail_mem_orthogonal
-- name    : GlobalTheory.EisRestrictSplit.witt_frame_tail_mem_orthogonal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:50:21.229177+00:00
-- url     : https://prove2.me/theorems/22fd6bf4-9f22-5378-ba77-df4a6563a83c
-- title:
--   Eis Restrict Split: witt frame tail mem orthogonal
-- statement:
--   The Eis Restrict Split construction uses the witt frame tail mem orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLatticeSplit.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLatticeSplit.lean#L45-L57

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_cb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSplit
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ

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
variable {σ J}

theorem GlobalTheory.EisRestrictSplit.witt_frame_tail_mem_orthogonal {r : ℕ} {X Y : Matrix (Fin n) (Fin (r + 1)) E} (hσ : IsCMExt F E σ) (hJ : IsHermND σ J)
    (hW : IsWittFrame σ J X Y) (j : Fin r) :
    (fun k => X k j.succ) ∈ V0 σ J X Y ∧ (fun k => Y k j.succ) ∈ V0 σ J X Y := by sorry
