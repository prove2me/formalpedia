-- Prove2me | solution 1 for GlobalTheory.MemN.GoodEx.Gen.exc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:17:56.653919+00:00
-- url     : https://prove2.me/submissions/22b7c417-5bb4-43b3-b4f6-63573284ef77

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Theorems.hex_f5.hex_d8.Thm_GlobalTheory_MemN_GoodEx_frob_inj
import Theorems.hex_c5.hex_1d.Thm_GlobalTheory_MemN_GoodEx_mem_roots_minpoly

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
namespace Gen
theorem _root_.solution {d : ℕ} {T : Finset (ZMod g)ˣ} {x y : Fbar g} (h : Gen d T x) {l s a : ℕ} (hl : l.Prime)
    (hy : y ∈ rootsBar (minpoly (ZMod g) x)) (ha : 0 < a) (had : a < d) (he : (y ^ l ^ s) ^ g ^ a = y ^ l ^ s) :
    Exc g d l := by
  obtain ⟨i, -, rfl⟩ := mem_roots_minpoly hy
  refine h.2.2.1 l s a hl ha had (frob_inj i ?_)
  rw [pow_right_comm (x ^ l ^ s), pow_right_comm x (l ^ s), he]
end Gen
end GlobalTheory.MemN.GoodEx
