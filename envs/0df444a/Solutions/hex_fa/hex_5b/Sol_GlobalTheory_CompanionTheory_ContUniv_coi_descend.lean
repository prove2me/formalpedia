-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.coi_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:36:36.37665+00:00
-- url     : https://prove2.me/submissions/2d9dfd8f-fb65-4305-a860-dc95f59c1c34

import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_0a.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsCoarsenToLowerLevel
import Theorems.hex_be.hex_dd.Thm_GlobalTheory_CompanionTheory_ContUniv_coi_fiber
import Theorems.hex_1c.hex_3e.Thm_GlobalTheory_CompanionTheory_ContUniv_chain_pow
import Theorems.hex_73.hex_e8.Thm_GlobalTheory_CompanionTheory_ContUniv_mul_sub_pow
import Theorems.hex_d2.hex_8f.Thm_GlobalTheory_CompanionTheory_ContUniv_val_modEq
import Theorems.hex_8d.hex_30.Thm_GlobalTheory_CompanionTheory_ContUniv_sharp_xi_pow
import Theorems.hex_e1.hex_cb.Thm_GlobalTheory_CompanionTheory_ContUniv_sharp_xi_period
import Theorems.hex_e5.hex_39.Thm_CrystallineSemistableComparison_PAlg_IsTest_idem
import Theorems.hex_c9.hex_24.Thm_GlobalTheory_CompanionTheory_ContUniv_sharp_sum
import Theorems.hex_60.hex_f3.Thm_GlobalTheory_CompanionTheory_RootsLC_sharp_sum
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContUniv
theorem _root_.solution (ε : Eps l) (t : PAlg l) (r : ℕ → t.A) (hr : ∀ m, r (m + 1) ^ l = r m)
    {m n : ℕ} (h : m ≤ n) (e : ZMod (l ^ n) → t.A) (he : CompleteOrthogonalIdempotents e)
    (hc : ∀ c, t.sharp (e c) * (t.sharp (r n) - t.sharp (t.s (ε.e n)) ^ c.val) = 0) :
    CompleteOrthogonalIdempotents
        (fun c : ZMod (l ^ m) => ∑ c' with ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)) c' = c, e c') ∧
      ∀ c : ZMod (l ^ m), t.sharp (∑ c' with ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)) c' = c, e c') *
        (t.sharp (r m) - t.sharp (t.s (ε.e m)) ^ c.val) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨coi_fiber _ he, fun c => ?_⟩
  rw [(sharp_sum t _ e (fun i _ => he.idem i) (fun i _ j _ hij => he.ortho hij)).1, Finset.sum_mul]
  refine Finset.sum_eq_zero fun c' hc' => ?_
  have hπ := (Finset.mem_filter.1 hc').2
  have h1 := mul_sub_pow (hc c') (l ^ d)
  rw [← map_pow, chain_pow hr, ← pow_mul, mul_comm c'.val, pow_mul, sharp_xi_pow] at h1
  have h2 : t.sharp (t.s (ε.e m)) ^ c'.val = t.sharp (t.s (ε.e m)) ^ c.val := by
    have hv := val_modEq (pow_dvd_pow l h) c'
    rw [hπ] at hv
    rw [pow_eq_pow_mod c'.val (sharp_xi_period ε t m), pow_eq_pow_mod c.val (sharp_xi_period ε t m)]
    exact congrArg _ hv
  rwa [h2] at h1
end GlobalTheory.CompanionTheory.ContUniv
