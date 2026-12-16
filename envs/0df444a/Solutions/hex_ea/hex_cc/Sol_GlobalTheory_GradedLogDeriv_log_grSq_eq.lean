-- Prove2me | solution 1 for GlobalTheory.GradedLogDeriv.log_grSq_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:35:26.144511+00:00
-- url     : https://prove2.me/submissions/64f2dbf8-6659-4b95-975c-5a4360a203f1

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_34.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugateStatement
import Definitions.hex_56.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDerivWirtingerDecompositionStatement
import Definitions.hex_05.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDefiniteLeadingMinorInverseBoundStatement
import Definitions.hex_e8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBoundStatement
import Definitions.hex_03.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceProductSubmatrixNormBoundStatement
import Definitions.hex_55.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMetricDerivativeBound
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MatDeriv GlobalTheory.GradedNorm Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexOrder Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GradedLogDeriv
namespace GlobalTheory.GradedLogDeriv
theorem _root_.solution {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (hM : M.PosDef) (i : Fin m) :
    Real.log (grSq M i) = Real.log (lminor M i.succ).re - Real.log (lminor M i.castSucc).re := by
  obtain ⟨h1, h1'⟩ := Complex.pos_iff.1 (lminor_pos hM i.succ)
  obtain ⟨h2, h2'⟩ := Complex.pos_iff.1 (lminor_pos hM i.castSucc)
  have e : grSq M i = (lminor M i.succ).re / (lminor M i.castSucc).re := by
    rw [grSq, Complex.div_re, ← h1', ← h2', Complex.normSq_apply, ← h2']
    field_simp
    ring
  rw [e, Real.log_div h1.ne' h2.ne']
end GlobalTheory.GradedLogDeriv
