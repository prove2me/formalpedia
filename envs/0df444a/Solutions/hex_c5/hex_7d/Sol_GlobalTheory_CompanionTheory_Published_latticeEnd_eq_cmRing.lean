-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Published.latticeEnd_eq_cmRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:29:38.708539+00:00
-- url     : https://prove2.me/submissions/1440f531-286d-444c-8929-4e9f5d502cb0

import Mathlib
import Definitions.hex_ec.hex_d2.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ComplexMultiplicationJPremises
import Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
import Definitions.hex_eb.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComplexMultiplicationJacquetShalika
import Theorems.hex_4f.hex_61.Thm_GlobalTheory_CompanionTheory_Published_lattice_eq_idealLattice
import Theorems.hex_1b.hex_c7.Thm_GroundTheory_Global_Elliptic_lattice_idealPeriodPair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Published
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
namespace GlobalTheory.CompanionTheory.Published
theorem _root_.solution [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {L : PeriodPair} (h : GlobalTheory.Published.IsIdealLattice 𝔞 L) :
    latticeEnd L = cmRing (algebraMap K ℂ) := by
  rw [← latticeEnd_ideal (algebraMap K ℂ) hK 𝔞]
  ext α
  show (∀ l ∈ L.lattice, α * l ∈ L.lattice) ↔
    ∀ l ∈ (idealPeriodPair (algebraMap K ℂ) hK 𝔞).lattice,
      α * l ∈ (idealPeriodPair (algebraMap K ℂ) hK 𝔞).lattice
  have e : (idealPeriodPair (algebraMap K ℂ) hK 𝔞).lattice = L.lattice := by
    rw [lattice_eq_idealLattice h]
    exact lattice_idealPeriodPair (algebraMap K ℂ) hK 𝔞
  rw [e]
end GlobalTheory.CompanionTheory.Published
