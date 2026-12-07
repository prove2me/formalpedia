-- Prove2me | Theorems.hex_42.hex_9d.Thm_GlobalTheory_T_local_matrix_diagonal_column_action
-- name    : GlobalTheory.T.local_matrix_diagonal_column_action
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:32:02.148916+00:00
-- url     : https://prove2.me/theorems/429d1ee9-3e79-5615-9509-98575a26e027
-- title:
--   T: local matrix diagonal column action
-- statement:
--   The T construction uses the local matrix diagonal column action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMatrixDiagonalColumnActionStatement.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMatrixDiagonalColumnActionStatement.lean#L12-L21

import Mathlib
import Definitions.hex_cb.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixDiagonalColumnAction
import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_f4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixDiagonalColumnActionStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_matrix_diagonal_column_action : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E)
    (v : HeightOneSpectrum (𝓞 F)) (x : GLoc σ J v) (e : (Fv F v ⊗[F] E)ˣ) (i : Fin r),
    (matHom _ σ J x).1 * X.map (inclR (F := F) (Fv F v)) =
        X.map (inclR (F := F) (Fv F v)) * Matrix.diagonal (Function.update 1 i (e : Fv F v ⊗[F] E)) →
    (matHom _ σ J x).1 * Y.map (inclR (F := F) (Fv F v)) =
        Y.map (inclR (F := F) (Fv F v)) * Matrix.diagonal (Function.update 1 i (sigR (Fv F v) σ ((e⁻¹ : (Fv F v ⊗[F] E)ˣ) : Fv F v ⊗[F] E))) →
    (∀ z : Fin n → E, (Formalism.UG.cT (σ : E →+* E) X * J) *ᵥ z = 0 → (Formalism.UG.cT (σ : E →+* E) Y * J) *ᵥ z = 0 →
        (matHom _ σ J x).1 *ᵥ (fun a => inclR (F := F) (Fv F v) (z a)) = fun a => inclR (F := F) (Fv F v) (z a)) →
    GlobalTheory.LeviBlockRealization.IsBlockCentre σ J X Y i (GlobalTheory.Doubling.ideleAt F E v e) (emb σ J v x) := by sorry
