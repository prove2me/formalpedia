-- Prove2me | Theorems.hex_2d.hex_c7.Thm_GlobalTheory_GeoLevel_MarkRel_div
-- name    : GlobalTheory.GeoLevel.MarkRel.div
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:58:25.83881+00:00
-- url     : https://prove2.me/theorems/2dc797bd-1c7b-5168-9eca-9505d59c88ae
-- title:
--   Mark Rel: div
-- statement:
--   The Mark Rel construction uses the div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPinnedOfIsUnf.lean#L71-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPinnedOfIsUnf.lean#L71-L87

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameInvariantLevelAction
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_c4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryOfSabMap
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeByMatricesReflAndCompStatement
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoLevel
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}

theorem GlobalTheory.GeoLevel.MarkRel.div {A A' : Datum H} {Λ Λ' : Submodule (𝓞 E) (Fin r → E)}
    {φ : A.La ≃ₗ[𝓞 E] Λ} {φ' : A'.La ≃ₗ[𝓞 E] Λ'} {t : Dw.La →ₗ[𝓞 E] A.La} {t' : Dw.La →ₗ[𝓞 E] A'.La}
    {γ : Dw.La →ₗ[𝓞 E] Dw.La} {δ δ' : GL (Fin r) E} (h : MarkRel l φ φ' t t' γ δ) (h' : MarkRel l φ φ' t t' γ δ') :
    MarkRel l φ' φ' t' t' LinearMap.id (δ' * δ⁻¹) := by sorry
