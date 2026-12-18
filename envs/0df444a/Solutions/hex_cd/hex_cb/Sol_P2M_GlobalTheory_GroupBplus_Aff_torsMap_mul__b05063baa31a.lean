-- Prove2me | solution 1 for P2M_GlobalTheory_GroupBplus_Aff_torsMap_mul__b05063baa31a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T02:36:05.797495+00:00
-- url     : https://prove2.me/submissions/2a269f1f-761d-4170-ab54-b272dce09da9

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_38.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPrechartStatement
import Definitions.hex_d3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartGroupStatement
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparateStatement
import Definitions.hex_b5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTorsionPrechartCoverStatement
import Definitions.hex_d7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechartTranslateOrderStatement
import Definitions.hex_8b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOrderComultiplication
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {N : ℕ}
namespace GlobalTheory.GroupBplus.Aff
theorem _root_.solution {B C : Type} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (x y : Tors G N B) : torsMap φ (x * y) = torsMap φ x * torsMap φ y :=
  Subtype.ext (MonObj.comp_mul _ _ _)
end GlobalTheory.GroupBplus.Aff
