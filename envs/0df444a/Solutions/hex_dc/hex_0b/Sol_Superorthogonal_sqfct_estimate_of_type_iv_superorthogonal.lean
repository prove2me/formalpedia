-- Prove2me | solution 1 for Superorthogonal.sqfct_estimate_of_type_iv_superorthogonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:23:30.537386+00:00
-- url     : https://prove2.me/submissions/1fafde16-fb4d-4504-ad05-4fcd770e8587

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_9a.hex_c0.Def_LeanSuperorthogonality_Auto_MainTheorem
public import Definitions.hex_09.hex_d8.Def_LeanSuperorthogonality_Auto_PointwiseEstimate
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Definitions.hex_6b.hex_d9.Def_LeanSuperorthogonality_Theorems
public import Theorems.hex_27.hex_1b.Thm_Superorthogonal_Auto_sqfct_estimate_of_type_iv_superorthogonal


set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
open Superorthogonal
open MeasureTheory Nat Set Complex SchwartzMap Function FourierTransform
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α)
variable {ι : Type*}
variable {r : ℕ}
open GPRY
namespace Superorthogonal
theorem _root_.solution [Countable ι]
    [Fact (1 ≤ (2 * (r : ENNReal)))] (hr : 1 ≤ r)
    {f : ι → Lp ℂ (2 * r) μ} (hf : TypeIVSuperorthogonal μ (fun i ↦ f i) r)
    (hsum : ∀ᵐ x ∂μ, Summable fun j ↦ ‖f j x‖ ^ 2)
    (hsq : MemLp (sqfct <| fun i ↦ f i) (2 * r) μ) :
    Summable f ∧ ENNReal.ofReal ‖∑' j, f j‖ ≤ C r * eLpNorm (sqfct <| fun i ↦ f i) (2 * r) μ  :=
  Auto.sqfct_estimate_of_type_iv_superorthogonal μ hr hf hsum hsq
end Superorthogonal
