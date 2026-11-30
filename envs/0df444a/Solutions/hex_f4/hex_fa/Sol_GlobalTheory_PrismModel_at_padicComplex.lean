-- Prove2me | solution 1 for GlobalTheory.PrismModel.at_padicComplex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:16:51.42229+00:00
-- url     : https://prove2.me/submissions/8483c208-2068-40e0-9491-76052b57efb9

import Mathlib
import Definitions.hex_b0.hex_98.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonneAt_6d5b8d090c035a09
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_eb.hex_a8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCobOneOfIntegral_e8a0983066bf6169
import Theorems.hex_b5.hex_76.Thm_GlobalTheory_PrismModel_isIntegers_padicComplex
import Theorems.hex_45.hex_37.Thm_GlobalTheory_PrismModel_exists_system
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_eb.hex_be.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_not_isUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct Coalgebra
open GlobalTheory GlobalTheory.PrismModel
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
namespace GlobalTheory.PrismModel
theorem _root_.solution (h : PrismaticDieudonne) (p : ℕ) [Fact p.Prime] :
    ∃ (_ : Fact ¬IsUnit (p : 𝓞_ℂ_[p])) (_ : IsAdicComplete (span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p])
      (ε : PreTilt 𝓞_ℂ_[p] p) (hε : IsPrimitiveSystem ε), PrismaticDieudonneAt hε := by
  have H := isIntegers_padicComplex p
  have i1 : Fact ¬IsUnit (p : 𝓞_ℂ_[p]) := ⟨IsIntegers.not_isUnit (p := p) H⟩
  have i2 : IsAdicComplete (span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p] := IsIntegers.isAdicComplete (p := p) H
  obtain ⟨ε, hε⟩ := exists_system p ℂ_[p] 𝓞_ℂ_[p] H
  exact ⟨i1, i2, ε, hε, h p ℂ_[p] 𝓞_ℂ_[p] H ε hε⟩
end GlobalTheory.PrismModel
