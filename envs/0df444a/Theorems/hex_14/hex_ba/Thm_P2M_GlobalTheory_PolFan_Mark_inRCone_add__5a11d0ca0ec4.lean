-- Prove2me | Theorems.hex_14.hex_ba.Thm_P2M_GlobalTheory_PolFan_Mark_inRCone_add__5a11d0ca0ec4
-- name    : P2M_GlobalTheory_PolFan_Mark_inRCone_add__5a11d0ca0ec4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:30:21.588395+00:00
-- url     : https://prove2.me/theorems/14baa379-186e-583d-9e54-836c38474dc8
-- title:
--   P2 M Global Theory Pol Fan Mark in RCone add  5a11d0ca0ec4: P2 M Global Theory Pol Fan Mark in RCone add  5a11d0ca0ec4
-- statement:
--   The P2 M Global Theory Pol Fan Mark in RCone add  5a11d0ca0ec4 construction uses the P2 M Global Theory Pol Fan Mark in RCone add  5a11d0ca0ec4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanMarkedFormUniqueInCell.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanMarkedFormUniqueInCell.lean#L67-L73

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_c5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimLeOfAddCellGenerators
import Definitions.hex_2b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeCellOfInFaceOfCellFormCMFieldStatement
import Definitions.hex_ad.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellLeastDimVanishesWhereFormVanishesDiagonalStatement
import Definitions.hex_38.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvFunEvalZAddOfLinearOnRealConeStatement
import Definitions.hex_2d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSummandsOfEvalZAdditiveCellStatement
import Definitions.hex_f7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRankLeOfInRealConePolyhedralCellStatement
import Definitions.hex_16.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanMarkedFormUniqueInCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.Mark
variable {X : Type} [AddCommGroup X]

theorem P2M_GlobalTheory_PolFan_Mark_inRCone_add__5a11d0ca0ec4 {m : ℕ} {v : Fin m → LinearMap.BilinForm ℤ X} {β x : LinearMap.BilinForm ℤ X}
    (hβ : InRCone v β) (hx : InRCone v x) : InRCone v (β + x) := by sorry

alias «GlobalTheory».«PolFan».«Mark».«inRCone_add'» := P2M_GlobalTheory_PolFan_Mark_inRCone_add__5a11d0ca0ec4
