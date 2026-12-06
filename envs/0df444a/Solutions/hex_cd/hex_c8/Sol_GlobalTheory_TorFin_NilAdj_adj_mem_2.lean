-- Prove2me | solution 2 for GlobalTheory.TorFin.NilAdj.adj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:39:23.061102+00:00
-- url     : https://prove2.me/submissions/dbcf2e38-f7a4-4479-b3a3-c3d73fed876a

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_a9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStable
import Theorems.hex_39.hex_6a.Thm_GlobalTheory_TorFin_NilAdj_exists_smul_of_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.NilAdj
namespace GlobalTheory.TorFin.NilAdj
theorem _root_.solution {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ} (hJ : Jᴴ = J) (hdet : IsUnit J.det) {x : Fin n → ℂ}
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y ∈ nilRad J x) : J⁻¹ * Yᴴ * J ∈ nilRad J x := by
  obtain ⟨h1, h2, h3⟩ := hY
  have hsφ : star (star x ᵥ* J) = J *ᵥ x := by rw [star_vecMul, star_star, hJ]
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ← hsφ, ← star_vecMul, h2, star_zero, mulVec_zero]
  · rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_vecMul (star x) J, mul_nonsing_inv J hdet, vecMul_one,
      ← star_mulVec, h1, star_zero, zero_vecMul]
  · have hker : ∀ w, (star x ᵥ* J) ⬝ᵥ w = 0 → (star (J *ᵥ v) ᵥ* Y) ⬝ᵥ w = 0 := by
      intro w hw
      obtain ⟨a, ha⟩ := h3 w hw
      rw [← dotProduct_mulVec, ha, dotProduct_smul]
      have : star (J *ᵥ v) ⬝ᵥ x = 0 := by
        have e := star_dotProduct_star (star x) (J *ᵥ v)
        rw [star_star] at e
        rw [dotProduct_comm, e, dotProduct_comm, dotProduct_mulVec, hv, star_zero]
      rw [this, smul_zero]
    obtain ⟨b, hb⟩ := exists_smul_of_ker _ _ hker
    refine ⟨star b, ?_⟩
    have e : Yᴴ *ᵥ (J *ᵥ v) = star b • (J *ᵥ x) := by
      have := congrArg star hb
      rw [star_vecMul, star_star, star_smul, hsφ] at this
      exact this
    rw [← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, nonsing_inv_mul J hdet, one_mulVec]
end GlobalTheory.TorFin.NilAdj
