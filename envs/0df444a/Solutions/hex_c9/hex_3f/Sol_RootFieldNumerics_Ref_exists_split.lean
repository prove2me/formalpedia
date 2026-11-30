-- Prove2me | solution 1 for RootFieldNumerics.Ref.exists_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:07:24.448821+00:00
-- url     : https://prove2.me/submissions/8aa59cba-9e06-4a8d-a8c9-978a21e6d2cf

import Mathlib
import Definitions.hex_e0.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapComp
import Definitions.hex_09.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DiscriminantEigenProjector
import Definitions.hex_15.hex_d0.Def_Development_WeilBound_CoreStatements_FlagImmersions_InvNatCastMem
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
namespace RootFieldNumerics.Ref
theorem _root_.solution (S : Finset ℕ) (m : ℕ) (hm : 0 < m) :
    ∃ a b : ℕ, m = a * b ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ∈ S) ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∉ S := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => exact ⟨1, 1, rfl, fun p hp h => absurd (Nat.dvd_one.1 h) hp.ne_one,
      fun p hp h => absurd (Nat.dvd_one.1 h) hp.ne_one⟩
  | prime r hr =>
    by_cases h : r ∈ S
    · exact ⟨r, 1, (mul_one r).symm, fun p hp hd => ((Nat.prime_dvd_prime_iff_eq hp hr).1 hd) ▸ h,
        fun p hp h => absurd (Nat.dvd_one.1 h) hp.ne_one⟩
    · exact ⟨1, r, (one_mul r).symm, fun p hp h => absurd (Nat.dvd_one.1 h) hp.ne_one,
        fun p hp hd => ((Nat.prime_dvd_prime_iff_eq hp hr).1 hd) ▸ h⟩
  | mul x y hx hy =>
    obtain ⟨a, b, e, h1, h2⟩ := hx (Nat.pos_of_mul_pos_right hm)
    obtain ⟨a', b', e', h1', h2'⟩ := hy (Nat.pos_of_mul_pos_left hm)
    refine ⟨a * a', b * b', by rw [e, e']; ring, fun p hp hd => ?_, fun p hp hd => ?_⟩
    · exact ((Nat.Prime.dvd_mul hp).1 hd).elim (h1 p hp) (h1' p hp)
    · exact ((Nat.Prime.dvd_mul hp).1 hd).elim (h2 p hp) (h2' p hp)
end RootFieldNumerics.Ref
