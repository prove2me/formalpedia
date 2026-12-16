-- Prove2me | Theorems.hex_27.hex_74.Thm_GlobalTheory_LocM_MapComp_isBas_iff
-- name    : GlobalTheory.LocM.MapComp.isBas_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:29:43.537145+00:00
-- url     : https://prove2.me/theorems/27744530-c3d7-5079-bd38-09a9b192a3bc
-- title:
--   Map Comp: is Bas iff
-- statement:
--   The Map Comp construction uses the is Bas iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingHomExtValuationSubring.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingHomExtValuationSubring.lean#L25-L40

import Mathlib
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingHomExtValuationSubring
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LieLocBasis GlobalTheory.ShFam.EigLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (IsUnivChart sp)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.MapComp
attribute [local instance] Over.cartesianMonoidalCategory
variable {k N N' : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N'] {m : ℕ}

theorem GlobalTheory.LocM.MapComp.isBas_iff (M : Submodule k N) (b : Fin m → N) :
    IsBas M b ↔ Function.Injective (Fintype.linearCombination k b) ∧
      LinearMap.range (Fintype.linearCombination k b) = M := by sorry
