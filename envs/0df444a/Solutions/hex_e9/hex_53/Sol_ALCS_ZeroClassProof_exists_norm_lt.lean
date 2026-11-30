-- Prove2me | solution 1 for ALCS.ZeroClassProof.exists_norm_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:21.239502+00:00
-- url     : https://prove2.me/submissions/a33e3493-ece6-46b4-b6ca-ecb64c239987

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Theorems.hex_40.hex_18.Thm_ALCS_ZeroClassProof_normRange_nonempty

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open scoped BigOperators
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
open ALCS.ZeroClassProof
variable (S : ALCS 𝕜 X U ∞)
namespace ALCS.ZeroClassProof
theorem _root_.solution (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ‖S.Φ t‖ < ell S + ε := by
  by_contra hn
  have hbad : ell S + ε ≤ ell S := by
    apply le_csInf (normRange_nonempty S)
    rintro y ⟨t, ht, rfl⟩
    exact le_of_not_gt (fun hlt => hn ⟨t, ht, hlt⟩)
  linarith
end ALCS.ZeroClassProof
