-- Prove2me | solution 1 for GlobalTheory.PerfdLat.OmegaProj.unit_mul_apply_al
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:00:05.031231+00:00
-- url     : https://prove2.me/submissions/dfd4b339-897d-427b-aab7-16d9f254d2ec

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection
import Theorems.hex_1c.hex_85.Thm_GlobalTheory_PerfdLat_OmegaProj_apply_al
import Theorems.hex_a3.hex_62.Thm_GlobalTheory_PerfdLat_b_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.OmegaProj
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
namespace GlobalTheory.PerfdLat.OmegaProj
theorem _root_.solution (u : (S.R)ˣ) (hb : ∀ m', b D c.dual m' = (u : S.R) • c.dual.alDual (D.toLie G.dual m'))
    (m' : D.Cov G.dual) (x : Fin G.height → S.R) :
    (u : S.R) * (D.toLie G.dual m') (c.al x) = ∑ j, x j * fontaineTheta S.R p (coord D c.dual m' j) := by
  rw [apply_al, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrFun (hb m') j
  rw [b_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [h]
  ring
end GlobalTheory.PerfdLat.OmegaProj
