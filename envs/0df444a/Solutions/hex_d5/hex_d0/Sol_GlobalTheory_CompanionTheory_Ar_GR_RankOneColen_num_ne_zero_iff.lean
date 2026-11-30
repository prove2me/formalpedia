-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.RankOneColen.num_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:23:01.936896+00:00
-- url     : https://prove2.me/submissions/c0395214-0209-449a-8457-9eb363ef80f8

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigen
import Definitions.hex_f3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalCharacterIdealPowers
import Definitions.hex_1f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusPowersStatement
import Definitions.hex_3d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.RankOneColen
namespace GlobalTheory.CompanionTheory.Ar.GR.RankOneColen
theorem _root_.solution {p f : ℕ} (hp : 0 < p) (d : Fin f → Fin p) :
    num d ≠ 0 ↔ ∃ n, (d n : ℕ) ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    have hc' : ∀ n, (d n : ℕ) = 0 := fun n => by_contra (fun hn => hc ⟨n, hn⟩)
    apply h
    simp [num, hc']
  · rintro ⟨n, hn⟩ h
    apply hn
    rw [num] at h
    have h' := (Finset.sum_eq_zero_iff.mp h) n (Finset.mem_univ _)
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact h''
    · exact absurd h'' (pow_ne_zero _ hp.ne')
end GlobalTheory.CompanionTheory.Ar.GR.RankOneColen
