-- Prove2me | solution 1 for GlobalTheory.MemN.GoodEx.mem_roots_minpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:42:58.484132+00:00
-- url     : https://prove2.me/submissions/3d283fb2-0038-4376-b6d0-d2a21e5e6943

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Theorems.hex_bb.hex_b0.Thm_GlobalTheory_CuspGL_roots_minpoly_eq_map_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.CyclotomicNorms
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.GoodEx
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.MemN.GoodEx
theorem _root_.solution {x y : Fbar g} (h : y ∈ rootsBar (minpoly (ZMod g) x)) :
    ∃ i, i < (minpoly (ZMod g) x).natDegree ∧ y = x ^ g ^ i := by
  unfold rootsBar at h
  rw [GlobalTheory.CuspGL.roots_minpoly_eq_map_range (F := ZMod g) x, Nat.card_zmod] at h
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 h
  exact ⟨i, Multiset.mem_range.1 hi, rfl⟩
end GlobalTheory.MemN.GoodEx
