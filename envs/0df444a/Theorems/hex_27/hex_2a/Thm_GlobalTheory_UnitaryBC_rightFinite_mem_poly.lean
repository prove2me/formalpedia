-- Prove2me | Theorems.hex_27.hex_2a.Thm_GlobalTheory_UnitaryBC_rightFinite_mem_poly
-- name    : GlobalTheory.UnitaryBC.rightFinite_mem_poly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:42:47.639068+00:00
-- url     : https://prove2.me/theorems/272ad3a2-8fed-5cfc-b7e0-e5ec91b46035
-- title:
--   Unitary BC: right Finite mem poly
-- statement:
--   The Unitary BC construction uses the right Finite mem poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RightFiniteMemPoly.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RightFiniteMemPoly.lean#L10-L22

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemOfFiniteDimensionalSpanRightTranslatesStatement
import Definitions.hex_e7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CompactSpaceDefiniteUnitaryInfinitePointsStatement
import Definitions.hex_3b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryCoordinateAlgebraDenseStatement
import Definitions.hex_54.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RightFiniteMemPoly
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.UnitaryBC

theorem GlobalTheory.UnitaryBC.rightFinite_mem_poly : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (f : infU E n → ℂ), Continuous f → FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : infU E n => fun x : infU E n => f (x * k))) → f ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j} := by sorry
