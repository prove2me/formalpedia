-- Prove2me | Theorems.hex_3a.hex_3a.Thm_GlobalTheory_LocM_FibTrdeg_mem_of_factor
-- name    : GlobalTheory.LocM.FibTrdeg.mem_of_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:58:47.059285+00:00
-- url     : https://prove2.me/theorems/3a3a649c-a82d-55ec-ad8c-3f029999ba32
-- title:
--   Fib Trdeg: mem of factor
-- statement:
--   The Fib Trdeg construction uses the mem of factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartResidueTrdegEq.lean#L46-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartResidueTrdegEq.lean#L46-L64

import Mathlib
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiag
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CorrespondenceDiagonal
import Definitions.hex_63.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointEqOfFlagAt
import Definitions.hex_5d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPtOfFlagAt
import Definitions.hex_58.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameDescendsSubfieldStatement
import Definitions.hex_15.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeometricPointAlgebraicStatement
import Definitions.hex_47.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrdegLeGeneratorsStatement
import Definitions.hex_3c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldGeneratedSpecStatement
import Definitions.hex_00.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartResidueTrdegEq
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FibTrdeg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.LocM.FibTrdeg.mem_of_factor (Z : Mdl Y i₀) (a : Fin Z.m) {K : Type} [Field K] (L : Subfield K) (ψ : Γ(Z.X, (Z.U a).1) →+* K)
    (w : Sp L ⟶ Z.X) (h : spMap L.subtype ≫ w = spMap ψ ≫ Z.chart a) (r : Γ(Z.X, (Z.U a).1)) : ψ r ∈ L := by sorry
