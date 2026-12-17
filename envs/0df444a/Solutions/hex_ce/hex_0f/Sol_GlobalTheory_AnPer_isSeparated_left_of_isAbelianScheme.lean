-- Prove2me | solution 1 for GlobalTheory.AnPer.isSeparated_left_of_isAbelianScheme
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:28:26.757479+00:00
-- url     : https://prove2.me/submissions/97745023-7769-48ad-82be-f15ccc9bea0b

import Mathlib
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_f6.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveCrystallineBaseChangeNilpotentThickeninStatement
import Definitions.hex_fb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPeriodEqPeriodOverThickeningStatement
import Definitions.hex_2e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentOfNilpotentDividedPowersIdealStatement
import Definitions.hex_cc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCycleExtensionTaylorPeriodOfThickeningCo
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Filter Topology TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AnPer GlobalTheory.PeriodFamily
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AnPer
namespace GlobalTheory.AnPer
theorem _root_.solution {R : Type} [CommRing R] (A : Over (Sp R)) [GrpObj A]
    (h : IsAbelianScheme A) : A.left.IsSeparated := by
  have h1 : IsProper A.hom := h.proper
  have h2 : IsSeparated A.hom := inferInstance
  rw [Scheme.isSeparated_iff, ← terminal.comp_from A.hom]
  infer_instance
end GlobalTheory.AnPer
