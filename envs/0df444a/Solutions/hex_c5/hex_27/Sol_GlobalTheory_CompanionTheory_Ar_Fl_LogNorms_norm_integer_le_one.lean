-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.LogNorms.norm_integer_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:02:54.228914+00:00
-- url     : https://prove2.me/submissions/5365b0b4-d0ed-4f59-b443-00696b0942f1

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_9d.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsOfNonzeroAdelic
import Theorems.hex_4d.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_val_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.LogNorms
namespace GlobalTheory.CompanionTheory.Ar.Fl.LogNorms
theorem _root_.solution (p : ℕ) [Fact p.Prime] {k : Type} [Field k] (ι : k →+* ℂ_[p])
    (a : 𝓞 k) : ‖ι (a : k)‖ ≤ 1 :=
  HT.LatBasic.val_le_one (NormedField.valuation (K := ℂ_[p])) ι a
end GlobalTheory.CompanionTheory.Ar.Fl.LogNorms
