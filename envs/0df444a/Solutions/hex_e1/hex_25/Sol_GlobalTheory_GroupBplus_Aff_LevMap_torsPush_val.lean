-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.LevMap.torsPush_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:39:17.800431+00:00
-- url     : https://prove2.me/submissions/ca19c94a-36fc-4f48-86b1-9c5564d1fec2

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_82.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparateStatement
import Definitions.hex_46.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureLocalPointsStatement
import Definitions.hex_a2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPairingFunctorialStatement
import Definitions.hex_52.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointSection
import Definitions.hex_8a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalOfLocalPrime
import Definitions.hex_f1.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureDivisibilityMap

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
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.LevMap
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
variable {N N' : ℕ} (h : N ∣ N') (f : G ⟶ G) [IsMonHom f]
namespace GlobalTheory.GroupBplus.Aff.LevMap
theorem _root_.solution {B : Type} [CommRing B] [Algebra R B] (z : Tors G N B) :
    (torsPush h f z).1 = z.1 ≫ f := rfl
end GlobalTheory.GroupBplus.Aff.LevMap
