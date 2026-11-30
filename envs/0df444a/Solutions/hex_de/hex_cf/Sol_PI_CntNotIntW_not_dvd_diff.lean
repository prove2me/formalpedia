-- Prove2me | solution 1 for PI.CntNotIntW.not_dvd_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:28:26.52519+00:00
-- url     : https://prove2.me/submissions/9044388c-a3b9-4ccb-a3d8-6b4a28646128

import Mathlib
import Definitions.hex_2f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_FrIntGOfDelta
import Definitions.hex_ae.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_ValOneOfNotMem
import Definitions.hex_d5.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGDiff
import Theorems.hex_43.hex_12.Thm_PI_CntNotIntW_ell_mem
import Theorems.hex_b9.hex_6a.Thm_PI_CntNotIntW_ell_not_mem_sq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
variable {D : Formalism.BasicNotions.D7}
namespace PI.CntNotIntW
theorem _root_.solution (p : PlF D)
    (sg : Loc.SplitAt (D.s.atP p).Fp (D.s.atP p).Ep (D.s.atP p).cj (Loc.resChar p)) :
    ¬ p.asIdeal ∣ differentIdeal ℤ (𝓞 D.host.F) := by
  haveI hℓ : Fact (Loc.resChar p).Prime := (D.s.atP p).ellPrime
  have hmem := ell_mem p
  have hsq := ell_not_mem_sq p sg
  have hle : Ideal.span {((Loc.resChar p : ℕ) : 𝓞 D.host.F)} ≤ p.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).2 hmem
  obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.2 hle
  haveI hPm : p.asIdeal.IsMaximal := p.isMaximal
  have hcop : IsCoprime p.asIdeal Q := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    have h1 : p.asIdeal = p.asIdeal ⊔ Q := Ideal.IsMaximal.eq_of_le hPm hne le_sup_left
    have h2 : Q ≤ p.asIdeal := by
      rw [h1]
      exact le_sup_right
    apply hsq
    have h3 : Ideal.span {((Loc.resChar p : ℕ) : 𝓞 D.host.F)} ≤ p.asIdeal ^ 2 := by
      rw [hQ, sq]
      exact Ideal.mul_mono_right h2
    exact (Ideal.span_singleton_le_iff_mem _).1 h3
  have hmap : p.asIdeal * Q =
      Ideal.map (algebraMap ℤ (𝓞 D.host.F)) (Ideal.span {((Loc.resChar p : ℕ) : ℤ)}) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, ← hQ]
  haveI : (Ideal.span {((Loc.resChar p : ℕ) : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hℓ.out).irreducible
  haveI : NeZero (Loc.resChar p) := ⟨hℓ.out.ne_zero⟩
  haveI : Finite (ℤ ⧸ Ideal.span {((Loc.resChar p : ℕ) : ℤ)}) :=
    Finite.of_equiv _ (Int.quotientSpanNatEquivZMod (Loc.resChar p)).symm.toEquiv
  exact not_dvd_differentIdeal_of_isCoprime ℤ (p := Ideal.span {((Loc.resChar p : ℕ) : ℤ)})
    p.asIdeal Q hcop hmap
end PI.CntNotIntW
