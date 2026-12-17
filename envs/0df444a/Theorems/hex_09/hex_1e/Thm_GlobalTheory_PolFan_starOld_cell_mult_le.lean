-- Prove2me | Theorems.hex_09.hex_1e.Thm_GlobalTheory_PolFan_starOld_cell_mult_le
-- name    : GlobalTheory.PolFan.starOld_cell_mult_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:05:37.849286+00:00
-- url     : https://prove2.me/theorems/091ee853-78e0-53e5-b75a-cf907e748a68
-- title:
--   Pol Fan: star Old cell mult le
-- statement:
--   The Pol Fan construction uses the star Old cell mult le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarSubdivisionOldCellMultiplicityLe.lean#L17-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarSubdivisionOldCellMultiplicityLe.lean#L17-L61

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Definitions.hex_f7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyFanFaceCutByIntLinearFormIsCellStatement
import Definitions.hex_a6.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedFormCellMultiplicityPosStatement
import Definitions.hex_b1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLinFormCutFaceOfCellInConeStatement
import Definitions.hex_9b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLinFormCutFaceOfFaceOfConeStatement
import Definitions.hex_54.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqSubfamilyOfFaceSimplicialConePrimitiveStatement
import Definitions.hex_db.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCardTorsionQuotSpanDvdOfRangeSubsetStatement
import Definitions.hex_16.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRescalePrimitiveLinearIndependentCellStatement
import Definitions.hex_cc.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionOldCellMultiplicityLe
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.starOld_cell_mult_le (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ)
    (φ lab w ψ' : InvFun (𝓞 E))
    (hDom : ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X],
      Dominates H.bar X)
    (hφ : IsPolyFan H.bar q φ) (hlab : SimpLab H.bar q φ lab) (M : ℕ) (hM : maxMult H.bar q φ ≤ M)
    (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X]
    (hX : Module.finrank (𝓞 E) X ≤ q) (n : ℕ) (γ' : Fin n → LinearMap.BilinForm ℤ X) (hγ' : IsCell H.bar ψ' γ')
    (hli' : LinearIndependent ℤ γ') (hp' : ∀ i, IsPrim H.bar (⟨γ' i, hγ'.mem i⟩ : balForms H.bar X))
    (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (hγφ : IsCell H.bar φ γ) (hγψ : IsCell H.bar ψ' γ)
    (hw : ∀ β ∈ balForms H.bar X, (∀ y, 0 ≤ β y y) → InRCone γ β → w.evalZ β = 0)
    (hin : ∀ j, InRCone γ (γ' j)) :
    ∃ hφ' : IsCell H.bar φ γ', cellMult H.bar (fun i => (⟨γ' i, hφ'.mem i⟩ : balForms H.bar X)) ≤ M ∧
      ∀ β ∈ balForms H.bar X, (∀ y, 0 ≤ β y y) → InRCone γ' β → w.evalZ β ≠ 1 := by sorry
