-- Prove2me | Theorems.hex_1e.hex_ac.Thm_GlobalTheory_PolFan_Mark_Exist_inFace_iff
-- name    : GlobalTheory.PolFan.Mark.Exist.inFace_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:25:14.691912+00:00
-- url     : https://prove2.me/theorems/1eac4379-2ca1-5d3a-ad9b-4339f061a30f
-- title:
--   Exist: in Face iff
-- statement:
--   The Exist construction uses the in Face iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanExistsMarkedFormInCell.lean#L172-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanExistsMarkedFormInCell.lean#L172-L196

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {q : ℕ} {ψ lab : InvFun (𝓞 E)}
  {X : Type} [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X]

theorem GlobalTheory.PolFan.Mark.Exist.inFace_iff (hψ : IsPolyFan H.bar q ψ) (hl : IsCarrierDim H.bar q ψ lab) (hX : Module.finrank (𝓞 E) X ≤ q)
    (hD : Dominates H.bar X) {m : ℕ} {τ : Fin m → LinearMap.BilinForm ℤ X} (hτ : IsCell H.bar ψ τ)
    {β : LinearMap.BilinForm ℤ X} (hβ : InRCone τ β) (hr : (genRank τ : ℝ) ≤ lab.evalZ β) (x : LinearMap.BilinForm ℤ X) :
    InFace H.bar ψ lab β x ↔ InRCone τ x := by sorry
