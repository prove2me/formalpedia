-- Prove2me | Theorems.hex_01.hex_fd.Thm_GlobalTheory_PolFan_Mark_eq_of_primitive_of_smul_eq
-- name    : GlobalTheory.PolFan.Mark.eq_of_primitive_of_smul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:23:04.128271+00:00
-- url     : https://prove2.me/theorems/01fd1f26-603e-5021-a07b-d1a79824324b
-- title:
--   Mark: eq of primitive of smul eq
-- statement:
--   The Mark construction uses the eq of primitive of smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanMarkedFormUniqueInCell.lean#L20-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanMarkedFormUniqueInCell.lean#L20-L46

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
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.Mark
variable {X : Type} [AddCommGroup X]

theorem GlobalTheory.PolFan.Mark.eq_of_primitive_of_smul_eq {β β' : LinearMap.BilinForm ℤ X}
    (hp : ∀ (k : ℕ) (γ : LinearMap.BilinForm ℤ X), (k : ℤ) • γ = β → k = 1)
    (hp' : ∀ (k : ℕ) (γ : LinearMap.BilinForm ℤ X), (k : ℤ) • γ = β' → k = 1)
    {k k' : ℕ} (hk : 0 < k) (h : (k : ℤ) • β = (k' : ℤ) • β') : β = β' := by sorry
