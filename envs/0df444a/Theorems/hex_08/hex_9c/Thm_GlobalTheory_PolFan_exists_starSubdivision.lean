-- Prove2me | Theorems.hex_08.hex_9c.Thm_GlobalTheory_PolFan_exists_starSubdivision
-- name    : GlobalTheory.PolFan.exists_starSubdivision
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:45:41.60637+00:00
-- url     : https://prove2.me/theorems/089ccfc6-fe86-53e9-9fb4-b501f67fd269
-- title:
--   Pol Fan: exists star Subdivision
-- statement:
--   The Pol Fan construction uses the exists star Subdivision property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStarSubdivisionInvariantPolyhedralFan.lean#L16-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStarSubdivisionInvariantPolyhedralFan.lean#L16-L51

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_f1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionDepthHostFixingAutInvariantStatement
import Definitions.hex_78.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionFunctionIntegralStrictlyConStatement
import Definitions.hex_4e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionFunctionLinearOnCellsStatement
import Definitions.hex_d8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionCellMemStarConeOrCentrelessStatement
import Definitions.hex_c7.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyFanOfStarSubdivisionCellsStatement
import Definitions.hex_70.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionSubordinateToFanStatement
import Definitions.hex_b3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionInvariantPolyhedralFan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.exists_starSubdivision : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) (ψ w : InvFun (𝓞 E)), (∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Dominates H.bar X) → IsPolyFan H.bar q ψ → IsTwInv H ψ → IsTwInv H w → IsCentreSet H.bar q ψ w → ∃ ψ' : InvFun (𝓞 E), IsPolyFan H.bar q ψ' ∧ IsTwInv H ψ' ∧ Subordinate H.bar q ψ' ψ ∧ IsStarOf H.bar q ψ w ψ' := by sorry
