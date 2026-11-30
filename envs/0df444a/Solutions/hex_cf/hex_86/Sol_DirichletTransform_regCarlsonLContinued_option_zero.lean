-- Prove2me | solution 1 for DirichletTransform.regCarlsonLContinued_option_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:07:31.91667+00:00
-- url     : https://prove2.me/submissions/e5041fd2-682b-4db7-84f3-a08233be48d9

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
public import Theorems.hex_87.hex_1c.Thm_DirichletTransform_regCarlsonRContinued_option_zero


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution [Nonempty ι] (t : ℂ)
    {b : Option ι → ℂ} (hb : b none = 0)
    {z : Option ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonLContinued t z hz b =
      regCarlsonLContinued t (z ∘ some) (fun i => hz (some i)) (b ∘ some) := by
  unfold regCarlsonLContinued
  congr 1
  funext s
  exact regCarlsonRContinued_option_zero s hb hz
end DirichletTransform
