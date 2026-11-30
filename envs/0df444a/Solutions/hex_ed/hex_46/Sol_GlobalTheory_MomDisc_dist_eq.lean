-- Prove2me | solution 1 for GlobalTheory.MomDisc.dist_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:23:05.003001+00:00
-- url     : https://prove2.me/submissions/588fcc59-2bd9-458b-9e20-dcde2dec9b10

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProdStatement
import Definitions.hex_c1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEq
import Theorems.hex_4a.hex_b7.Thm_GlobalTheory_MomOne_TorsionReduction_torsion_integral_and_distinct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MomDisc
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomDisc
theorem _root_.solution (M : Mdl q) (hOk : M.Ok) {n : ℕ} (hc : Nat.Coprime n q) {p p' : ℂ}
    (hp : (n : ℂ) * p ∈ M.L.lattice) (hp' : (n : ℂ) * p' ∈ M.L.lattice) (h1 : p ∉ M.L.lattice)
    (h2 : p' ∉ M.L.lattice) (h3 : p + p' ∉ M.L.lattice) (h4 : p - p' ∉ M.L.lattice) :
    ‖M.ι (M.L.weierstrassP p - M.L.weierstrassP p')‖ = ‖M.ι (M.c ^ 2)‖ := by
  have hc0 : M.c ≠ 0 := by
    have h := hOk
    unfold GlobalTheory.MomOne.Mdl.Ok at h
    exact h.1
  have hxd := (GlobalTheory.MomOne.TorsionReduction.torsion_integral_and_distinct q M n hOk hc).2
    p p' hp hp' h1 h2 h3 h4
  have hne : ‖M.ι (M.c ^ 2)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero M.ι).mpr (pow_ne_zero 2 hc0))
  have e : M.ι (M.x p) - M.ι (M.x p') =
      M.ι (M.L.weierstrassP p - M.L.weierstrassP p') / M.ι (M.c ^ 2) := by
    rw [← map_sub, ← map_div₀]
    congr 1
    unfold GlobalTheory.MomOne.Mdl.x
    ring
  rw [e, norm_div, div_eq_one_iff_eq hne] at hxd
  exact hxd
end GlobalTheory.MomDisc
