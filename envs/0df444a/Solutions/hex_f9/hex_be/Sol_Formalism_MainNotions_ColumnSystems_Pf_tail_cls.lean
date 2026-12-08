-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tail_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T05:40:50.772482+00:00
-- url     : https://prove2.me/submissions/cbfda525-e54f-4e31-9564-3657d7bb7f85

import Definitions.hex_3c.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestRawTail1Of
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Theorems.hex_4a.hex_e3.Thm_Formalism_MainNotions_ColumnSystems_Pf_inWj_div
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_96.hex_bb.Thm_Formalism_MainNotions_ColumnSystems_Pf_C_mul_eq_smul
import Theorems.hex_2d.hex_0f.Thm_Formalism_MainNotions_LemmaBAlt_lift_substitution_coeff_divisible
import Theorems.hex_f1.hex_73.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_isGLW_one__d4eeafc193fa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {w : O} {mm : ℝ} {n o : ℕ} {σ : RHH O X}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hw : w ≠ 0) {f sg : RHH O X} {od : ℕ} {dg : X.TT × Bool → ℕ} (hf : IsFac w f od sg)
    (hH : ∀ m ∈ sg.support, ndM X m = od) (hL : lift1 X O w f ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) dg)
    (hS : sg ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) dg) :
    TCls w dg od 1 (C ((algebraMap O (KK O) w ^ od)⁻¹) * lift1 X O w f - sg) := by
  classical
  have hK : algebraMap O (KK O) w ≠ 0 := fun h0 => hw (IsFractionRing.injective O (KK O) (by rw [h0, map_zero]))
  intro M
  constructor
  · intro h l
    have hmem : C ((algebraMap O (KK O) w ^ od)⁻¹) * lift1 X O w f - sg ∈
        Pol (KK O) (ι := X.TT × Bool) (X.m + 1) dg := by
      refine Submodule.sub_mem _ ?_ hS
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ hL
    have := ((MvPolynomial.mem_restrictSupport_iff _).1 hmem) (Finset.mem_coe.2 (MvPolynomial.mem_support_iff.2 h))
    exact this l
  · have e : C ((algebraMap O (KK O) w ^ od)⁻¹) * lift1 X O w f - sg =
        C ((algebraMap O (KK O) w ^ od)⁻¹) * (lift1 X O w f - (w ^ od) • sg) := by
      rw [mul_sub, ← C_mul_eq_smul, ← mul_assoc, ← C_mul, map_pow, inv_mul_cancel₀ (pow_ne_zero _ hK), C_1, one_mul]
    by_cases hnd : ndM X M - od ≤ 1
    · rw [max_eq_left hnd, e]
      exact inWj_div hw hf.sym M
    · have hgt : od < ndM X M := by omega
      have h0 : sg.coeff M = 0 := by
        by_contra h
        have := hH M (MvPolynomial.mem_support_iff.2 h)
        omega
      obtain ⟨a, ha⟩ := lift_substitution_coeff_divisible X.p X.n' O w (hhLetters X.TT) 1 1 (isGLW_one' _) f hf.inA M
      refine ⟨a, ?_⟩
      rw [max_eq_right (by omega), coeff_sub, h0, sub_zero, coeff_C_mul]
      have ha' : (lift1 X O w f).coeff M = algebraMap O (KK O) (w ^ ndM X M * a) := ha
      rw [ha']
      have : ndM X M = od + (ndM X M - od) := by omega
      conv_lhs => rw [this]
      rw [pow_add, mul_assoc, map_mul, map_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hK), one_mul]
end Formalism.MainNotions.ColumnSystems.Pf
