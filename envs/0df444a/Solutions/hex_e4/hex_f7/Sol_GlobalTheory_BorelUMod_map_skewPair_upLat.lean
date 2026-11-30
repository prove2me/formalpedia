-- Prove2me | solution 1 for GlobalTheory.BorelUMod.map_skewPair_upLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T12:17:29.694821+00:00
-- url     : https://prove2.me/submissions/8389cdb0-ede7-4e85-ba6b-6d383318ddba

import Mathlib
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_e1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemGUIffAdjJ
import Definitions.hex_f3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexUpLatEqSq
import Theorems.hex_0e.hex_31.Thm_GlobalTheory_BorelUMod_adjJ_add
import Theorems.hex_47.hex_74.Thm_GlobalTheory_BorelUMod_adjJ_adjJ
import Theorems.hex_69.hex_ad.Thm_GlobalTheory_BorelUMod_adjJ_smul
import Theorems.hex_89.hex_26.Thm_GlobalTheory_BorelUMod_smul_mem_upLat
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero



set_option autoImplicit false
open GlobalTheory.LGrp GlobalTheory.BorelUMod Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.BorelUMod
variable {L : Type} [Field L] {n : ℕ}
variable [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.BorelUMod
theorem _root_.solution {σ : L →+* L} (hσ : ∀ x, σ (σ x) = x) (hv : ∀ x, Valued.v (σ x) = Valued.v x)
    {θ d : L} (hθ : Valued.v θ ≤ 1) (hθ1 : θ + σ θ = 1) (hd : Valued.v d = 1) (hd1 : σ d = -d)
    {c : Fin n → Fin n → ℤ} (hc : ∀ i j, c j.rev i.rev = c i j) :
    (upLat L c).map (skewPair σ θ d) = (upLat L c ⊓ skewJ σ n).prod (upLat L c ⊓ skewJ σ n) := by
  have hd0 : d ≠ 0 := fun e => by simp [e] at hd
  have hσθ : σ θ = 1 - θ := by linear_combination hθ1
  apply le_antisymm
  · rintro _ ⟨X, hX, rfl⟩
    have hs : X + adjJ σ X ∈ upLat L c := add_mem hX (adjJ_mem_upLat hv hc hX)
    refine ⟨⟨(upLat L c).sub_mem hX (smul_mem_upLat hθ hs), ?_⟩, ⟨smul_mem_upLat hd.le hs, ?_⟩⟩
    · show adjJ σ (X - θ • (X + adjJ σ X)) = -(X - θ • (X + adjJ σ X))
      rw [adjJ_sub, adjJ_smul, adjJ_add, adjJ_adjJ hσ, hσθ]
      module
    · show adjJ σ (d • (X + adjJ σ X)) = -(d • (X + adjJ σ X))
      rw [adjJ_smul, adjJ_add, adjJ_adjJ hσ, hd1]
      module
  · rintro ⟨A, B⟩ ⟨⟨hA, hA'⟩, ⟨hB, hB'⟩⟩
    have hA2 : adjJ σ A = -A := hA'
    have hB2 : adjJ σ B = -B := hB'
    have hv' : Valued.v (θ * d⁻¹) ≤ 1 := by simpa [hd] using hθ
    refine ⟨A + (θ * d⁻¹) • B, add_mem hA (smul_mem_upLat hv' hB), ?_⟩
    have key : A + (θ * d⁻¹) • B + adjJ σ (A + (θ * d⁻¹) • B) = d⁻¹ • B := by
      rw [adjJ_add, adjJ_smul, hA2, hB2, map_mul, map_inv₀, hd1, hσθ, inv_neg]
      module
    show (A + (θ * d⁻¹) • B - θ • (A + (θ * d⁻¹) • B + adjJ σ (A + (θ * d⁻¹) • B)),
      d • (A + (θ * d⁻¹) • B + adjJ σ (A + (θ * d⁻¹) • B))) = (A, B)
    rw [key, smul_smul, smul_smul, mul_inv_cancel₀ hd0, one_smul, add_sub_cancel_right]
end GlobalTheory.BorelUMod
