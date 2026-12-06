-- Prove2me | Theorems.hex_07.hex_fd.Thm_GlobalTheory_HodgeTateLevel_hom_ext_open
-- name    : GlobalTheory.HodgeTateLevel.hom_ext_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:32:26.17466+00:00
-- url     : https://prove2.me/theorems/07fd62eb-e427-5c9a-8ecf-2c29a1e5a605
-- title:
--   Hodge Tate Level: hom ext open
-- statement:
--   The Hodge Tate Level construction uses the hom ext open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelReductionHolds.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelReductionHolds.lean#L44-L50

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Definitions.hex_c4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMap
import Definitions.hex_52.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelReductionHolds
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HodgeTateLevel
open GlobalTheory.KernelNoTorsion GlobalTheory.TangentPow GlobalTheory.TorsionCharacter GlobalTheory.HTLat.OmegaRank GlobalTheory.GmPoints
open GlobalTheory.CompHt.FormalChar GlobalTheory.RaynaudTorsionMap GlobalTheory.HodgeTateImage

theorem GlobalTheory.HodgeTateLevel.hom_ext_open {O : Type} [CommRing O] {G : Over (Sp O)} [GrpObj G] {N : ℕ} {H T : Over (Sp O)}
    (j : H ⟶ torsion G N) [IsOpenImmersion j.left] {w w' : T ⟶ H}
    (h : w ≫ j ≫ torsion.ι G N = w' ≫ j ≫ torsion.ι G N) : w = w' := by sorry
