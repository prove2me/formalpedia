-- Prove2me | solution 1 for GlobalTheory.PerfdLat.not_isUnit_zeta_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:34:35.153441+00:00
-- url     : https://prove2.me/submissions/87c5a345-177a-4738-81da-0982172405e5

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Theorems.hex_42.hex_27.Thm_ReciprocityTheory_PGsh_Ainf_zeta_succ_pow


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
open CategoryTheory WittVector Ideal
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
attribute [instance] PrismData.projective PrismData.finite
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
variable (S : CycPerfd p)
namespace GlobalTheory.PerfdLat
theorem _root_.solution : ¬IsUnit (zeta S.ε 1 - 1) := fun h => (Fact.out : ¬IsUnit (p : S.R)) <| by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) (zeta S.ε 1 - 1) 1
  rw [sub_add_cancel, zeta_succ_pow, S.zeta_zero, one_pow] at hr
  exact isUnit_of_dvd_unit ⟨-((zeta S.ε 1 - 1) * r), by linear_combination -hr⟩ (h.pow p)
end GlobalTheory.PerfdLat
