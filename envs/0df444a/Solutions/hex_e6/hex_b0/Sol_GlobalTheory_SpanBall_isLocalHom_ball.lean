-- Prove2me | solution 1 for GlobalTheory.SpanBall.isLocalHom_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T04:48:06.283575+00:00
-- url     : https://prove2.me/submissions/8f54010b-2319-448c-870f-62fc55ef2c61

import Mathlib
import Definitions.hex_df.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TanRel
import Definitions.hex_23.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrVal
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_6e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FiniteSublevel
import Definitions.hex_5c.hex_ea.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsSecNeZero
import Definitions.hex_6d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilySectionSpanPullbacksUnitBall
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_47.hex_ac.Thm_GlobalTheory_OneBasis_ModelBasis_mem_maximalIdeal
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.DVR IsLocalRing
noncomputable section
open GlobalTheory GlobalTheory.SpanBall
open TWM TWO SectionScalarValuation
namespace GlobalTheory.SpanBall
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {C : Type} [NontriviallyNormedField C] [Algebra (FractionRing V) C]
    (hC : CExt V (maximalIdeal V) C) (S : ValuationSubring C) (hS : ∀ x, x ∈ S ↔ ‖x‖ ≤ 1) :
    IsLocalHom ((algVF (F := C) (V := V)).codRestrict S.toSubring fun x => (hS _).2 (hC.1 x)) where
  map_nonunit x hx := by
    by_contra hxu
    have hm : x ∈ maximalIdeal V := (mem_maximalIdeal x).2 hxu
    have h1 : ‖algVF (F := C) (V := V) x‖ < 1 := hC.2 x hm
    obtain ⟨u, hu⟩ := hx
    have a1 : ‖((u : S) : C)‖ ≤ 1 := (hS _).1 (u : S).2
    have a2 : ‖(((u⁻¹ : Sˣ) : S) : C)‖ ≤ 1 := (hS _).1 ((u⁻¹ : Sˣ) : S).2
    have e : ((u : S) : C) * (((u⁻¹ : Sˣ) : S) : C) = 1 := by
      rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
    have e' : ‖((u : S) : C)‖ * ‖(((u⁻¹ : Sˣ) : S) : C)‖ = 1 := by rw [← norm_mul, e, norm_one]
    have hux : ((u : S) : C) = algVF (F := C) (V := V) x := by rw [hu]; rfl
    rw [← hux] at h1
    nlinarith [mul_le_mul_of_nonneg_left a2 (norm_nonneg ((u : S) : C)), norm_nonneg (((u⁻¹ : Sˣ) : S) : C)]
end GlobalTheory.SpanBall
