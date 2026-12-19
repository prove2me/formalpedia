-- Prove2me | Theorems.hex_3b.hex_3a.Thm_UpperTheory_Ru_crystallineComparison_JQ_prj_diag
-- name    : UpperTheory.Ru.crystallineComparison.JQ.prj_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T16:03:53.241664+00:00
-- url     : https://prove2.me/theorems/3b3a16e6-8ea9-574b-96d6-249812a9f2bb
-- title:
--   JQ: prj diag
-- statement:
--   The JQ construction uses the prj diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/AdmissibleOfPiDecomposition.lean#L229-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/AdmissibleOfPiDecomposition.lean#L229-L244

import Definitions.hex_74.hex_bf.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NilToPhiAlt
import Definitions.hex_37.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_AdmissibleSequenceExact
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelOfMem
import Definitions.hex_65.hex_3f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AdmissibleOfPiDecomposition
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst TensorProduct Module Matrix
open UpperTheory.Gal.crystallineComparison UpperTheory.Ru.crystallineComparison GlobalTheory.CrysSubRep
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.JQ
variable {L : Type} [Field L] {a : ℕ} (c : Fin a → ℕ)

theorem UpperTheory.Ru.crystallineComparison.JQ.prj_diag {D : Matrix (Fin a) (Fin a) L} (hD : ∀ i j, c i ≠ c j → D i j = 0) (m : ℕ) (x : Fin a → L) :
    (prj c m (D *ᵥ x) : Fin a → L) = D *ᵥ (prj c m x : Fin a → L) := by sorry
