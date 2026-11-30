-- Prove2me | solution 1 for PI.OrbBoundFW.sum_Wc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:32:22.280055+00:00
-- url     : https://prove2.me/submissions/dabf1d47-0a8d-4d99-aa3e-c6af2372e382

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_d6.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SumWcLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}
namespace PI.OrbBoundFW
theorem _root_.solution {X : Inst D L} {E : Ent D} (hS : Shape D L X E) {p : ℕ} [Fact p.Prime] (h : OrbOK D p)
    (u : D.what₂.Word) {i : ℕ} (hi : i < D.R.m) (z : Pl D)
    (Th : MvPowerSeries (ZMod (nP D p) × Fin (D.R.N i) × Fin (D.R.N (i + 1))) ℂ_[p]) :
    ∑ s ∈ (orbLoc E p h u i z Th).TT, ((orbLoc E p h u i z Th).Wc s : ℝ) ≤
      (topsOrb D p z : ℝ) * (L.sc.b + L.etaSz + 1 + 3 * L.Sc) := by
  have hcap : ∀ s, (((orbLoc E p h u i z Th).cap s : ℕ) : ℝ) ≤ L.sc.b + L.etaSz + 1 + 3 * L.Sc := by
    intro s
    have hc := hS.capW u i hi (orbMap D p z s)
    unfold Formalism.MainNotions.OrbitPlaces.Ent.cap at hc
    unfold Formalism.MainNotions.product_zeroth_first_parts.Loc.cap
    by_cases ht : IsTopPl D (orbMap D p z s)
    · have hs : s ∈ (orbLoc E p h u i z Th).TT := Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩
      rw [if_pos ht] at hc
      split_ifs
      exact hc
    · have hs : s ∉ (orbLoc E p h u i z Th).TT := fun hs => ht (Finset.mem_filter.1 hs).2
      rw [if_neg ht] at hc
      split_ifs
      exact hc
  have hB0 : 0 ≤ L.sc.b + L.etaSz + 1 + 3 * L.Sc := le_trans (Nat.cast_nonneg _) (hcap 0)
  have hW : ∀ s, (((orbLoc E p h u i z Th).Wc s : ℕ) : ℝ) ≤ L.sc.b + L.etaSz + 1 + 3 * L.Sc := by
    intro s
    have h1 : (orbLoc E p h u i z Th).Wc s ≤ ⌊L.sc.b + L.etaSz + 1 + 3 * L.Sc⌋₊ := by
      unfold Formalism.MainNotions.product_zeroth_first_parts.Loc.Wc
      apply csSup_le'
      rintro c ⟨j, -, -, rfl⟩
      exact Nat.le_floor (hcap _)
    exact (Nat.cast_le.2 h1).trans (Nat.floor_le hB0)
  calc ∑ s ∈ (orbLoc E p h u i z Th).TT, (((orbLoc E p h u i z Th).Wc s : ℕ) : ℝ)
      ≤ ∑ s ∈ (orbLoc E p h u i z Th).TT, (L.sc.b + L.etaSz + 1 + 3 * L.Sc) := Finset.sum_le_sum (fun s _ => hW s)
    _ = ((orbLoc E p h u i z Th).TT.card : ℝ) * (L.sc.b + L.etaSz + 1 + 3 * L.Sc) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = (topsOrb D p z : ℝ) * (L.sc.b + L.etaSz + 1 + 3 * L.Sc) := by
      unfold topsOrb
      rfl
end PI.OrbBoundFW
