-- Prove2me | solution 1 for GlobalTheory.TraceOrth.IsHomT.mem_ker
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:55:23.512642+00:00
-- url     : https://prove2.me/submissions/8a8aaa9f-c80b-4e43-af6a-197f26bc3dfb

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonality
import Theorems.hex_89.hex_d7.Thm_GlobalTheory_ThetaTrace_mem_transKer
import Theorems.hex_a0.hex_c4.Thm_GlobalTheory_TraceOrth_IsHomT_pointed
import Theorems.hex_b5.hex_e0.Thm_GlobalTheory_TraceOrth_IsHomT_transl
import Theorems.hex_49.hex_a9.Thm_GlobalTheory_TraceOrth_pt_transl
import Theorems.hex_6f.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_translPt_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section General
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
section Kernel
variable {A} {T : Over S}
end Kernel
end General
end GlobalTheory.ThetaTrace
end
end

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.TraceOrth
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {Y : Scheme.{0}} {x x' : Y ⟶ S}
variable {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left}
theorem solution (H : IsHomT Ψ) {d : Over.mk x ⟶ A} :
    d ∈ transKer A Ψ ↔ pt (𝟙 Y) (Category.id_comp x) d ≫ Ψ = pt (𝟙 Y) (Category.id_comp x') 1 := by
  constructor
  · intro hd
    have := congrArg (pt (𝟙 Y) (Category.id_comp x) (1 : Over.mk x ⟶ A) ≫ ·) (mem_transKer.1 hd)
    simp only [← Category.assoc, pt_transl, _root_.mul_one] at this
    exact ((congrArg (fun q => pt (𝟙 Y) (Category.id_comp x) q ≫ Ψ) (Category.id_comp d)).symm.trans this).trans
      H.pointed.2
  · intro hd
    rw [mem_transKer, H.transl hd, translT_one, Over.id_left, Category.comp_id]
