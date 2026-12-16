-- Prove2me | Theorems.hex_38.hex_13.Thm_P2M_GlobalTheory_PolFan_Mark_Exist_evalZ_zero__bca6a44356ea
-- name    : P2M_GlobalTheory_PolFan_Mark_Exist_evalZ_zero__bca6a44356ea
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:24:58.521485+00:00
-- url     : https://prove2.me/theorems/38133080-da92-5be5-af39-45e42b9aa7c1
-- title:
--   P2 M Global Theory Pol Fan Mark Exist eval Z zero  bca6a44356ea: P2 M Global Theory Pol Fan Mark Exist eval Z zero  bca6a44356ea
-- statement:
--   The P2 M Global Theory Pol Fan Mark Exist eval Z zero  bca6a44356ea construction uses the P2 M Global Theory Pol Fan Mark Exist eval Z zero  bca6a44356ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanExistsMarkedFormInCell.lean#L144-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanExistsMarkedFormInCell.lean#L144-L149

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_c5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimLeOfAddCellGenerators
import Definitions.hex_2b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeCellOfInFaceOfCellFormCMFieldStatement
import Definitions.hex_ad.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellLeastDimVanishesWhereFormVanishesDiagonalStatement
import Definitions.hex_f7.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvFunEvalZAddOfLinearOnRealCone
import Definitions.hex_66.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSummandsOfEvalZAdditiveCell
import Definitions.hex_bd.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteBilinFormAbsLe
import Definitions.hex_24.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BilinFormExistsPrimitiveOfNeZero
import Definitions.hex_9f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemClosureSumIndecomposableFaceOfAdditiveStatement
import Definitions.hex_04.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExistsMarkedFormInCell
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.Mark
open GlobalTheory.PolFan.Mark.Exist
variable {O : Type} [CommRing O] {bar : O → O} {q : ℕ} {ψ lab : InvFun O}
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X]
omit [Module.Projective O X]

theorem P2M_GlobalTheory_PolFan_Mark_Exist_evalZ_zero__bca6a44356ea (φ : InvFun O) : φ.evalZ (0 : LinearMap.BilinForm ℤ X) = 0 := by sorry

alias «GlobalTheory».«PolFan».«Mark».«Exist».«evalZ_zero'» := P2M_GlobalTheory_PolFan_Mark_Exist_evalZ_zero__bca6a44356ea
