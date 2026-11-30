-- Prove2me | solution 1 for DirichletTransform.regCarlsonRSlit_tangent_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:48:12.618333+00:00
-- url     : https://prove2.me/submissions/c77552db-520d-4bab-aff0-a0360b632b26

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_f9.hex_17.Def_Carlson_R_SlitRelations
public import Theorems.hex_84.hex_ed.Thm_DirichletTransform_regCarlsonRSlit_sub_dirichletUnit

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i j : ι) :
    (z i - z j) * (t * regCarlsonRSlit (t - 1) b z) =
      regCarlsonRSlit t (b - Pi.single j 1) z -
        regCarlsonRSlit t (b - Pi.single i 1) z := by
  rw [regCarlsonRSlit_sub_dirichletUnit t b hz j,
    regCarlsonRSlit_sub_dirichletUnit t b hz i]
  ring
end DirichletTransform
