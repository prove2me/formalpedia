-- Prove2me | Theorems.hex_1d.hex_70.Thm_GlobalTheory_T_flagRefinementBundle_dim_eq_base_add_card_aboveDiagonal
-- name    : GlobalTheory.T.flagRefinementBundle_dim_eq_base_add_card_aboveDiagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:09:46.75357+00:00
-- url     : https://prove2.me/theorems/1d708ab9-7851-5b58-82e1-4a997eaaec84
-- title:
--   T: flag Refinement Bundle dim eq base add card above Diagonal
-- statement:
--   The T construction uses the flag Refinement Bundle dim eq base add card above Diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagRefinementBundleDimEqBaseAddCardAboveDiagonaStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagRefinementBundleDimEqBaseAddCardAboveDiagonaStatement.lean#L11-L12

import Mathlib
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagRefinementBundleDimEqBaseAddCardAboveDiagona
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_d0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagRefinementBundleDimEqBaseAddCardAboveDiagonaStatement
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_FlagFibre_IsBlockSL2Embedding_card
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flagRefinementBundle_dim_eq_base_add_card_aboveDiagonal : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (X Y : Var F) (ι : Type) [Fintype ι] (m : ι → ℕ) (E : Fr (ratOf X) m 0) (E' : Fr (ratOf Y) m m) (φ : X.Fn →ₐ[F] Y.Fn) (f : Y.X ⟶ X.X) (hf : f ≫ X.str = Y.str), Refines E E' φ f → Y.dim = X.dim + Fintype.card (Cell m) := by sorry
