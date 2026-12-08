-- Prove2me | Theorems.hex_2b.hex_72.Thm_GlobalTheory_IwLine_first_cols
-- name    : GlobalTheory.IwLine.first_cols
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:01:24.913486+00:00
-- url     : https://prove2.me/theorems/2b72b810-4e59-5d79-8009-246b59d7f6a9
-- title:
--   Iw Line: first cols
-- statement:
--   The Iw Line construction uses the first cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsArchGlue.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsArchGlue.lean#L62-L65

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_f8.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairLatticeLocalSplitStatement
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorLatticeLocalStatement
import Definitions.hex_47.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanIwasawaMajorantFrameStatement
import Definitions.hex_89.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicArchimedeanEigenvectorStatement
import Definitions.hex_9e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelSubgroupAdjointScalarStatement
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchGlue
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory GlobalTheory.IwLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
omit [NumberField F] [NumberField E]

theorem GlobalTheory.IwLine.first_cols {r : ℕ} (A B : Matrix (Fin n) (Fin (r + 1)) E) :
    cT (σ : E →+* E) (A.submatrix id (fun _ : Fin 1 => 0)) * J * B.submatrix id (fun _ : Fin 1 => 0) =
      (cT (σ : E →+* E) A * J * B).submatrix (fun _ => 0) (fun _ => 0) := by sorry
