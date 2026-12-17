-- Prove2me | Theorems.hex_1c.hex_98.Thm_GlobalTheory_HTLine_Ratio_norm_pos_of_radical
-- name    : GlobalTheory.HTLine.Ratio.norm_pos_of_radical
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:26:43.358401+00:00
-- url     : https://prove2.me/theorems/1c9802b2-79ba-53ee-af97-2eeabdde67e4
-- title:
--   Ratio: norm pos of radical
-- statement:
--   The Ratio construction uses the norm pos of radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasRatioOfHasDRGalois.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasRatioOfHasDRGalois.lean#L69-L76

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_92.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineDomainFrameHasDRStatement
import Definitions.hex_57.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuationStatement
import Definitions.hex_41.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitTorsOfGenericLevelStatement
import Definitions.hex_7e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsionStatement
import Definitions.hex_e0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFrameResidueStatement
import Definitions.hex_21.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PresentationTangentCombinationStatement
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasRatioOfHasDRGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.HTLine GlobalTheory.HTLine.Ratio
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.HTLine.Ratio.norm_pos_of_radical {R C : Type} [CommRing R] [NormedField C] [CharZero C] (χ : R →+* C) {p : ℕ} (hp : p ≠ 0)
    {m : ℕ} {A : Fin m → R} (h : (p : R) ∈ (Ideal.span (Set.range A)).radical) : 0 < ‖fun j => χ (A j)‖ := by sorry
