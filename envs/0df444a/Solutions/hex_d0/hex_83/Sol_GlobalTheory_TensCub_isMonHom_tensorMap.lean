-- Prove2me | solution 1 for GlobalTheory.TensCub.isMonHom_tensorMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:55:47.248186+00:00
-- url     : https://prove2.me/submissions/37648a85-ed52-40f9-a7f7-3e0b5c3e4c1f

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_d3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPreDataCubicalStructureEqProdPulledBack
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_AdditionGraph_isMonHom_mul
import Theorems.hex_f6.hex_58.Thm_GlobalTheory_Balanced_isMonHom_mul
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.TensCub
namespace GlobalTheory.TensCub
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}
    (T : Tens D D' W) (k : (Fin r × Fin r) × Fin 4) : IsMonHom (tensP T k) := by
  letI := D.P.isAb.comm
  have := T.pr_hom k.1.1
  have := T.pr_hom k.1.2
  obtain ⟨⟨i, j⟩, m⟩ := k
  fin_cases m
  · exact GlobalTheory.Serre.isMonHom_mul _ _
  · exact T.pr_hom i
  · exact T.pr_hom j
  · exact GlobalTheory.Serre.isMonHom_one
end GlobalTheory.TensCub
