-- Prove2me | solution 1 for GlobalTheory.GreenBridge.theta_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:31:39.897142+00:00
-- url     : https://prove2.me/submissions/3375638f-a683-4c16-90c7-78b4efb5c122

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedMemRange
import Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumRangeEqRoots
import Theorems.hex_1a.hex_b4.Thm_GlobalTheory_GreenBridge_theta_uu
import Theorems.hex_e8.hex_6a.Thm_GlobalTheory_GLq_Model_thetaOf_gen_pow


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
open GlobalTheory GlobalTheory.GreenBridge
open Polynomial Formalism.CyclotomicNorms GlobalTheory.GLq
open scoped Classical
variable {g : ℕ} [hg : Fact g.Prime]
namespace GlobalTheory.GreenBridge
theorem _root_.solution (L : LabelDatum g) {d : ℕ} (hd : 0 < d) {x : Fbar g} (hx : x ^ (g ^ d - 1) = 1)
    (k : (KK g d)ˣ) : ((theta L hd hx k : ℂˣ) : ℂ) = thetaOf L d x (emb g d k) := by
  obtain ⟨n, rfl⟩ := uu_pow L hd k
  rw [map_pow, theta_uu, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, emb_uu,
    Model.thetaOf_gen_pow L hd hx n, tu, Units.val_mk0]
end GlobalTheory.GreenBridge
