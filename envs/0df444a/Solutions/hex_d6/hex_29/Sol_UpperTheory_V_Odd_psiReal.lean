-- Prove2me | solution 1 for UpperTheory.V.Odd.psiReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:12:59.047087+00:00
-- url     : https://prove2.me/submissions/612a06f4-768e-454d-a607-b7024732c03e

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_38.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_NormO
import Definitions.hex_93.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_BNzany
import Definitions.hex_c7.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ChiFacts
import Definitions.hex_40.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActFacts
import Definitions.hex_3f.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_PsiReal
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_1a.hex_40.Thm_UpperTheory_V_Base_normO
import Theorems.hex_ac.hex_dd.Thm_UpperTheory_V_Bern_b_nzany
import Theorems.hex_54.hex_27.Thm_UpperTheory_V_Bern_den_pos
import Theorems.hex_33.hex_1f.Thm_UpperTheory_V_Odd_actFacts
import Theorems.hex_39.hex_30.Thm_UpperTheory_V_Odd_chiFacts
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd
namespace UpperTheory.V.Odd
theorem _root_.solution :
    PsiBound → ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [Algebra ℚ Ω] [IsScalarTower ℚ E Ω] [IsAlgClosure E Ω] [IsAlgClosure ℚ Ω] [IsAbelianGalois ℚ E] (N : ℕ) [NeZero N] (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)), IsCycAct Ω N ρ → ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ¬ l ∣ Module.finrank ℚ E → ∀ (O : Subalgebra ℤ_[l] (PadicAlgCl l)) [IsDiscreteValuationRing O] [Module.Finite ℤ_[l] O] (e : ℕ), 1 ≤ e → ∀ ψ : (E ≃ₐ[ℚ] E) →* Oˣ, chiOf ρ ψ (-1) = (-1) ^ (e + 1) → psiLen (l := l) Ω e ψ ≠ ⊤ ∧ ((psiLen (l := l) Ω e ψ).toNat : ℝ) * Real.log l ≤ ((eO l O).toNat : ℝ) * -Real.log ‖alN (e + 1) (chiOf ρ ψ)‖ := by
  intro hPB E Ω _ _ _ _ _ _ _ _ _ _ N _ ρ hρ l _ hl2 hlE O _ _ e he ψ hψ
  obtain ⟨hsurj, -⟩ := actFacts E Ω N ρ hρ
  obtain ⟨-, hF⟩ := chiFacts E N ρ hsurj l O
  obtain ⟨-, a, ha⟩ := hF ψ (e + 1)
  have hle := hPB E Ω N ρ hρ l hl2 hlE O e he ψ hψ a ha
  have hB := (b_nzany (chiOf ρ ψ) (e + 1) (by omega) hψ).1
  have hane : (a : PadicAlgCl l) ≠ 0 := by
    rw [ha]
    simp only [alN]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (den_pos (Nat.pos_of_ne_zero (NeZero.ne N)) _).ne') hB
  have ha0 : a ≠ 0 := fun h => hane (by simp [h])
  have hval : IsDiscreteValuationRing.addVal O a ≠ ⊤ := by
    simpa [IsDiscreteValuationRing.addVal_eq_top_iff] using ha0
  refine ⟨ne_top_of_le_ne_top hval hle, ?_⟩
  have hn := normO l O a ha0
  have hpos : 0 < ‖(a : PadicAlgCl l)‖ := norm_pos_iff.mpr hane
  have hlog := congrArg Real.log hn
  rw [Real.log_pow, Real.log_pow, Real.log_inv] at hlog
  rw [← ha]
  have hmono : ((psiLen (l := l) Ω e ψ).toNat : ℝ) ≤ ((IsDiscreteValuationRing.addVal O a).toNat : ℝ) := by
    exact_mod_cast ENat.toNat_le_toNat hle hval
  have hl : 0 ≤ Real.log l := Real.log_nonneg (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  nlinarith [mul_le_mul_of_nonneg_right hmono hl]
end UpperTheory.V.Odd
