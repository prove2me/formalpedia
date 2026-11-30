-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_sizeSum_ac98f0a2f2a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:07.559853+00:00
-- url     : https://prove2.me/submissions/5a2d7b02-869c-4df9-9f8f-059c4569f5da

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_70.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz
import Theorems.hex_c0.hex_ce.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_sum_prod_le_5240ad7f63cb
import Theorems.hex_71.hex_5b.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_entry_inj_bd097dccec86
import Theorems.hex_67.hex_d1.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_psi_ge_b9f95c1e6fba
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (X : TermTie D) {u u' : D.what₂.Word} (hE : wordPairEntriesInLattice X u u') (hrd : 0 < D.host.rdE)
    (hf : 0 < D.R.f) (S : Finset (GramM D)) (sg : GramM D → ℝ) (hsg : ∀ Z ∈ S, 1 ≤ sg Z) (B : ℝ) (hB : 1 ≤ B)
    (hterm : ∀ Z ∈ S, ∃ t : D.s.Term u u', D.s.Gterm t ≠ 0 ∧ D.s.relevant t ∧ ZEquiv (termGramMatrix X t) Z)
    (hred : ∀ Z ∈ S, ∀ (j : ℕ) (I J : Fin j ↪o Fin (D.R.rS + 1)), (Z.submatrix I J).det ≠ 0 →
      ∏ τ, max 1 (UnitaryVolumeMass.absMinor D Z I J τ) ≤ B * sg Z ^ 4)
    (e : ℝ) (he : 12 * ((D.R.rS : ℝ) + 1) ^ 2 ≤ e) :
    ∑ Z ∈ S, sg Z ^ (-e) ≤ ((41 : ℝ) ^ D.R.f * B ^ 3) ^ ((D.R.rS + 1) ^ 2) := by
  classical
  choose Λ hΛ hmem using hE
  have hcard : Fintype.card (Fin (D.R.rS + 1) × Fin (D.R.rS + 1)) = (D.R.rS + 1) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
  have key := rows_sum_prod_le (fun i : Fin (D.R.rS + 1) × Fin (D.R.rS + 1) => Λ i.1 i.2)
    (fun i => hΛ i.1 i.2) S (fun Z => gramEntryFunction D Z)
    (fun Z hZ i => by
      obtain ⟨t, hG, hr, hz⟩ := hterm Z hZ
      exact hmem i.1 i.2 t Z hG hr hz)
    (fun Z _ Z' _ h => rows_entry_inj hrd hf Z Z' h)
  rw [hcard, D.what₂.card_Tau] at key
  have each : ∀ Z ∈ S, sg Z ^ (-e) ≤
      (B ^ 3) ^ ((D.R.rS + 1) ^ 2) * ∏ i : Fin (D.R.rS + 1) × Fin (D.R.rS + 1), sumOfSquaredModuli (gramEntryFunction D Z i) := by
    intro Z hZ
    have h1 := hsg Z hZ
    have s0 : 0 < sg Z := lt_of_lt_of_le one_pos h1
    have hM : 1 ≤ B * sg Z ^ 4 := by
      have : 1 ≤ sg Z ^ 4 := one_le_pow₀ h1
      nlinarith
    have hp : ((((B * sg Z ^ 4) ^ 3)⁻¹) ^ ((D.R.rS + 1) ^ 2)) ≤
        ∏ i : Fin (D.R.rS + 1) × Fin (D.R.rS + 1), sumOfSquaredModuli (gramEntryFunction D Z i) := by
      rw [← hcard, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun i _ => by positivity) fun i _ => rows_psi_ge hrd Z _ hM (hred Z hZ) i
    have hB3 : 0 < (B ^ 3) ^ ((D.R.rS + 1) ^ 2) := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp hB3.le)
    have e1 : (B ^ 3) ^ ((D.R.rS + 1) ^ 2) * (((B * sg Z ^ 4) ^ 3)⁻¹) ^ ((D.R.rS + 1) ^ 2) =
        (sg Z ^ (12 * (D.R.rS + 1) ^ 2))⁻¹ := by
      rw [← mul_pow, mul_pow B, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, inv_pow, ← pow_mul,
        ← pow_mul]
      congr 2
      ring
    rw [e1, ← Real.rpow_natCast, ← Real.rpow_neg s0.le]
    refine Real.rpow_le_rpow_of_exponent_le h1 ?_
    push_cast
    linarith
  calc ∑ Z ∈ S, sg Z ^ (-e)
      ≤ ∑ Z ∈ S, (B ^ 3) ^ ((D.R.rS + 1) ^ 2) *
          ∏ i : Fin (D.R.rS + 1) × Fin (D.R.rS + 1), sumOfSquaredModuli (gramEntryFunction D Z i) := Finset.sum_le_sum each
    _ = (B ^ 3) ^ ((D.R.rS + 1) ^ 2) *
          ∑ Z ∈ S, ∏ i : Fin (D.R.rS + 1) × Fin (D.R.rS + 1), sumOfSquaredModuli (gramEntryFunction D Z i) := by
        rw [Finset.mul_sum]
    _ ≤ (B ^ 3) ^ ((D.R.rS + 1) ^ 2) * ((41 : ℝ) ^ D.R.f) ^ ((D.R.rS + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = ((41 : ℝ) ^ D.R.f * B ^ 3) ^ ((D.R.rS + 1) ^ 2) := by rw [mul_pow, mul_comm]
end Formalism.MainNotions.BridgeLemma₂
