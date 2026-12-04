-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.scaled_lattice_nonzero_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:33:09.107186+00:00
-- url     : https://prove2.me/submissions/a68a609b-ac66-4689-874f-c2ed53ff4052

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
namespace Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
theorem _root_.solution (D : D7) : Formalism.MainNotions.PrimeDegreeVariant.Conclusion0 D := by
  have : ∀ k, NeZero (D.host.g k) := fun k => ⟨(D.host.g_prime k).ne_zero⟩
  intro Y hY
  unfold Formalism.BasicNotions.lam0
  rw [D.nd.restN_card_levelGroup_eq]
  have hNpos : ∀ k, 0 < Nat.card (GL (Fin D.R.r) (ZMod (D.host.g k))) := fun k => Nat.card_pos
  have hNle : ∀ k, Nat.card (GL (Fin D.R.r) (ZMod (D.host.g k))) ≤ D.host.g k ^ (D.R.r * D.R.r) := by
    intro k
    have h1 : Nat.card (GL (Fin D.R.r) (ZMod (D.host.g k))) ≤
        Nat.card (Fin D.R.r → Fin D.R.r → ZMod (D.host.g k)) :=
      Nat.card_le_card_of_injective (fun u : GL (Fin D.R.r) (ZMod (D.host.g k)) => ((u : Matrix _ _ _) :
        Fin D.R.r → Fin D.R.r → ZMod (D.host.g k))) (fun a b h => Units.ext h)
    have h2 : Nat.card (Fin D.R.r → Fin D.R.r → ZMod (D.host.g k)) = D.host.g k ^ (D.R.r * D.R.r) := by
      rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul]
    exact h2 ▸ h1
  have hg2 : ∀ k, (2 : ℝ) ≤ D.host.g k := fun k => by exact_mod_cast (D.host.g_prime k).two_le
  have hk : ∀ k, Real.log (Nat.card (GL (Fin D.R.r) (ZMod (D.host.g k))) : ℝ) ≤
      (D.R.r : ℝ) ^ 2 * Real.log (2 * Y) := by
    intro k
    have hNr : (Nat.card (GL (Fin D.R.r) (ZMod (D.host.g k))) : ℝ) ≤ (D.host.g k : ℝ) ^ (D.R.r * D.R.r) := by
      exact_mod_cast hNle k
    calc Real.log (Nat.card (GL (Fin D.R.r) (ZMod (D.host.g k))) : ℝ)
          ≤ Real.log ((D.host.g k : ℝ) ^ (D.R.r * D.R.r)) :=
          Real.log_le_log (by exact_mod_cast hNpos k) hNr
      _ = (D.R.r : ℝ) ^ 2 * Real.log (D.host.g k) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ (D.R.r : ℝ) ^ 2 * Real.log (2 * Y) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hg2 k]) (hY k)) (by positivity)
  push_cast
  rw [Real.log_prod (fun k _ => by have := hNpos k; positivity), Fin.sum_univ_two, Real.log_pow,
    Real.log_pow]
  have hf : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left (hk 0) hf, mul_le_mul_of_nonneg_left (hk 1) hf]
end Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
