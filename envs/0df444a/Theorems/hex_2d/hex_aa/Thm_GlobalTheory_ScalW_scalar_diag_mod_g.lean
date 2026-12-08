-- Prove2me | Theorems.hex_2d.hex_aa.Thm_GlobalTheory_ScalW_scalar_diag_mod_g
-- name    : GlobalTheory.ScalW.scalar_diag_mod_g
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T02:27:35.649658+00:00
-- url     : https://prove2.me/theorems/2daa6888-86db-525a-bfca-490a05c957a8
-- title:
--   Scal W: scalar diag mod g
-- statement:
--   The Scal W construction uses the scalar diag mod g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ScalarComplementFrameDiagModConductor.lean#L32-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ScalarComplementFrameDiagModConductor.lean#L32-L154

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuProj
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProjectionMovesTypeVectorsModLevel
import Definitions.hex_77.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsCharacterEqLinkedFrameCharacter
import Definitions.hex_03.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntAfApproxInterUnitConj
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Definitions.hex_02.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalWIdent
import Definitions.hex_7c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthProjHyperbolicNegativeSpanFixesBasisAndIdempStatement
import Definitions.hex_70.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthProjHyperbolicNegativeSpanSelfAdjointStatement
import Definitions.hex_92.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitaryScalarBlendSelfAdjointIdempotentStatement
import Definitions.hex_96.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalarBlendProjectionMemStabilizerAndCommutesStatement
import Definitions.hex_23.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCoprimeMultiplierOneSubNormCongrZeroStatement
import Definitions.hex_30.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NatCoprimeOfCongrMulOneSubModLevelStatement
import Definitions.hex_93.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WordElementConjOrthProjHyperbolicNegativeSpanEqStatement
import Definitions.hex_fe.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCoprimeMultiplierHyperbolicTermsNearRefereStatement
import Definitions.hex_e5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCoprimeMultiplierNegativeVectorTermNearStatement
import Definitions.hex_09.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthProjReferenceFrameOnFlagBasisModLevelStatement
import Definitions.hex_0a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameMatrixDiagonalModLevelOfDiagonalActionStatement
import Definitions.hex_b5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalarComplementFrameDiagModConductor
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.DIV GlobalTheory.FlagBasis GlobalTheory.LevNorm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ScalW
set_option maxHeartbeats 800000

theorem GlobalTheory.ScalW.scalar_diag_mod_g : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (β : GL (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F)), IsLiftFrame X.B.I X.B.g (flagVec X.e0 X.f0 X.z0 X.bw X.bwd) β → ∀ c : Formalism.L2.Herm.intAf X.B.I.F X.B.I.E, c * sigInt X.B.I c = 1 → (∀ N : ℕ, Nat.Coprime N X.B.g → ZMod' X.B.I N (1 - c.1)) → ∃ h ∈ Hfin X u, (∀ h' ∈ Hfin X u, h * h' = h' * h) ∧ ∃ x : GL (Fin X.B.I.n) (Formalism.L2.Herm.intAf X.B.I.F X.B.I.E), frGL β x = (((X.xu u)⁻¹ * h * X.xu u : X.B.I.Gf) : GL (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F)) ∧ ∀ i j, ZMod' X.B.I X.B.g (((x : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Formalism.L2.Herm.intAf X.B.I.F X.B.I.E)) - midDiag X.B.I.n D.R.rS D.R.k 1 c) i j).1 := by sorry
