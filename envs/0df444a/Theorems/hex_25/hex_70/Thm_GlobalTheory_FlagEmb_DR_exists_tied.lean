-- Prove2me | Theorems.hex_25.hex_70.Thm_GlobalTheory_FlagEmb_DR_exists_tied
-- name    : GlobalTheory.FlagEmb.DR.exists_tied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:12:35.707704+00:00
-- url     : https://prove2.me/theorems/2570e8ff-adfe-592e-b72d-53d5a3aeb835
-- title:
--   DR: exists tied
-- statement:
--   The DR construction uses the exists tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalSystemModelExists.lean#L177-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalSystemModelExists.lean#L177-L287

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_d7.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegralFlagCellOfValuedFieldStatement
import Definitions.hex_80.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothBaseAndNormalCoordinateRingStatement
import Definitions.hex_90.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLieEmbeddingProjectiveStatement
import Definitions.hex_c6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineRefinementLieEmbeddingStatement
import Definitions.hex_ef.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentCombinationEigenActionStatement
import Definitions.hex_24.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesAgreeOnLieEmbeddingChartStatement
import Definitions.hex_05.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDescendingLetterChainStatement
import Definitions.hex_8d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoverNormalProjectiveChartsStatement
import Definitions.hex_1b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartCompatibleStatement
import Definitions.hex_70.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartTransitionStatement
import Definitions.hex_64.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartFrameStatement
import Definitions.hex_c2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartSectionStatement
import Definitions.hex_3b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartValuesStatement
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_c2.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelExists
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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.DR
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
set_option maxHeartbeats 800000

theorem GlobalTheory.FlagEmb.DR.exists_tied (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (i : Idx H p) (hd : i₀.l.Dvd i.l)
    (hle : i₀.c.F ≤ i.c.F) :
    ∃ (Z : Mdl Y i₀) (L : FinLB (Y Z.i).X) (aff : ∀ i, IsAffineOpen (L.U i)) (M : ℕ) (crd : Crd (Y Z.i).t L M)
      (ι : Fin Z.m → Fin L.n) (ρ : ∀ a, Γ((Y Z.i).X, L.U (ι a)) →+* Γ(Z.X, (Z.U a).1))
      (g : ∀ en : En Dw.mult, Z.X ⟶ PSpace (Z.i.c.V W) (plN M en.1)), Z.i = i ∧ Comparison₂ Z.toPre L aff crd ι ρ g := by sorry
