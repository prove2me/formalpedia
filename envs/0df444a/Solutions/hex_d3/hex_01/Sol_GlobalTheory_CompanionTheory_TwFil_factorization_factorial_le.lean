-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwFil.factorization_factorial_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:51:08.097472+00:00
-- url     : https://prove2.me/submissions/6161cd28-cbef-4727-92b3-17b91940c3fc

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_df.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistFrobeniusFiltrationCompat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwFil
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.CompanionTheory.TwFil
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) : (k.factorial).factorization l ≤ k - 1 := by
  have hp : l.Prime := Fact.out
  rw [Nat.factorization_def _ hp]
  have h : (l - 1) * padicValNat l k.factorial < k := sub_one_mul_padicValNat_factorial_lt_of_ne_zero l (by omega)
  have h1 : 1 ≤ l - 1 := Nat.le_sub_of_add_le hp.two_le
  have h2 : padicValNat l k.factorial ≤ (l - 1) * padicValNat l k.factorial := Nat.le_mul_of_pos_left _ h1
  omega
end GlobalTheory.CompanionTheory.TwFil
