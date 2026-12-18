-- Prove2me | Theorems.hex_0b.hex_29.Thm_GlobalTheory_GroupBplus_Aff_ChartGrp_mincover
-- name    : GlobalTheory.GroupBplus.Aff.ChartGrp.mincover
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T22:59:22.600032+00:00
-- url     : https://prove2.me/theorems/0b296d32-5eb7-52dc-8c75-84480bdf23fc
-- title:
--   Chart Grp: mincover
-- statement:
--   The Chart Grp construction uses the mincover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPrechartGroup.lean#L49-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPrechartGroup.lean#L49-L62

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_d5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMapComp
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_6b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionChartRangeInjectiveEmbeddingStatement
import Definitions.hex_75.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveEmbeddingMinimalPrimeStatement
import Definitions.hex_17.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatAlgebraicTensorChartRingStatement
import Definitions.hex_b5.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartGroup
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.ChartGrp

theorem GlobalTheory.GroupBplus.Aff.ChartGrp.mincover : ∀ (R D : Type) [CommRing R] [CommRing D] [Algebra R D] (G : Over (Sp R)) (W : G.left.Opens) (u : SpAlg R D ⟶ G), (∀ P ∈ minimalPrimes D, Set.range (spOver (Ideal.Quotient.mkₐ R P) ≫ u).left ⊆ W) → Set.range u.left ⊆ W := by sorry
