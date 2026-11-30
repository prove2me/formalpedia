-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes.tameGenerator_of_strong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:19:34.168681+00:00
-- url     : https://prove2.me/submissions/7c1f0921-0eae-4f60-8aeb-b438de3d49d8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TameEigenvaluesTypePrimes
import Theorems.hex_95.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameEigenvaluesTypePrimes_exists_isFrobAtType

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes
open Polynomial Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable (D : D7)
namespace GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes
theorem _root_.solution (h : TameAtTypePrimeStrong D) : TameGeneratorAtTypePrime D := by
  intro σ i k hg v
  obtain ⟨φ, hφ⟩ := exists_isFrobAtType D k v
  exact ⟨(h σ i k hg v).2.1, φ, hφ, (h σ i k hg v).2.2 φ hφ⟩
end GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes
