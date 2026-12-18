-- Prove2me | Theorems.hex_15.hex_a8.Thm_GlobalTheory_HTLine_exists_lineModel_hodgeTate
-- name    : GlobalTheory.HTLine.exists_lineModel_hodgeTate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T06:26:32.191097+00:00
-- url     : https://prove2.me/theorems/15a8c27b-b099-5644-8e7b-d6bc283bcbc0
-- title:
--   HTLine: exists line Model hodge Tate
-- statement:
--   The HTLine construction uses the exists line Model hodge Tate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalSystemLevelGrowth.lean#L17-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalSystemLevelGrowth.lean#L17-L34

import Mathlib
import Definitions.hex_40.hex_b3.Def_Development_AbelianVarietyTheory_Statements_HeightBoundStatement_HTBoundSt
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMapStatement
import Definitions.hex_b4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelExistsStatement
import Definitions.hex_87.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDeRhamFlagStatement
import Definitions.hex_40.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LineModelTrueOfFalseStatement
import Definitions.hex_15.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelWithRatioStatement
import Definitions.hex_23.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasRatioOfHasDRGaloisStatement
import Definitions.hex_86.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemLevelGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.HTLine

theorem GlobalTheory.HTLine.exists_lineModel_hodgeTate : HTBoundSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p), p.Prime → (p : ℂ) ∈ W.nonunits → (N2 Y ∧ ∀ i, (Y i).SplitFibres ∧ (Y i).N3 ∧ (Y i).N4) → ∀ (i : Idx H p) (n : ℕ), i₀.l.Dvd i.l → i₀.c.F ≤ i.c.F → p ^ n ∣ i.l.A → 1 + 1 / ((p : ℝ) - 1) < n → ∀ st x, letterOf Dw st = some x → ∃ Z : Mdl Y i₀, Z.i = i ∧ (Z.ty = fun τ => Finset.range (Dw.mult τ + 1)) ∧ Nonempty (LineModel Z true st x) := by sorry
