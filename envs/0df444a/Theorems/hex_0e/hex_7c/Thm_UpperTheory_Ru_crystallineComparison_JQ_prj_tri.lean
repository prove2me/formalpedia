-- Prove2me | Theorems.hex_0e.hex_7c.Thm_UpperTheory_Ru_crystallineComparison_JQ_prj_tri
-- name    : UpperTheory.Ru.crystallineComparison.JQ.prj_tri
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T16:10:28.522533+00:00
-- url     : https://prove2.me/theorems/0e7c86b9-d0d2-5fb5-842f-d11c04ce230a
-- title:
--   JQ: prj tri
-- statement:
--   The JQ construction uses the prj tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/AdmissibleOfPiDecomposition.lean#L246-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/AdmissibleOfPiDecomposition.lean#L246-L263

import Definitions.hex_74.hex_bf.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NilToPhiAlt
import Definitions.hex_37.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_AdmissibleSequenceExact
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelOfMem
import Definitions.hex_65.hex_3f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AdmissibleOfPiDecomposition
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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

theorem UpperTheory.Ru.crystallineComparison.JQ.prj_tri {A D : Matrix (Fin a) (Fin a) L} (hA : A.BlockTriangular c) (hD : ∀ i j, D i j = if c i = c j then A i j else 0)
    {m : ℕ} {x : Fin a → L} (hx : x ∈ low L c m) :
    (prj c m (A *ᵥ x) : Fin a → L) = D *ᵥ (prj c m x : Fin a → L) := by sorry
