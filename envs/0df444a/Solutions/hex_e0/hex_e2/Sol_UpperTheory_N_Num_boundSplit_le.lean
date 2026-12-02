-- Prove2me | solution 1 for UpperTheory.N.Num.boundSplit_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:07:11.366712+00:00
-- url     : https://prove2.me/submissions/49b76d8b-bd07-4672-b6bd-3ba9b4198a26

import Mathlib
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_2e.hex_ba.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumParameters
import Definitions.hex_66.hex_03.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumSplit
import Theorems.hex_aa.hex_27.Thm_UpperTheory_N_Num_sum_locDeg_le
import Theorems.hex_75.hex_00.Thm_UpperTheory_N_Num_card_le_sum_locDeg
import Theorems.hex_17.hex_9c.Thm_UpperTheory_N_Num_vdel_nonneg
import Theorems.hex_f4.hex_13.Thm_UpperTheory_N_Num_vdel_le
import Theorems.hex_67.hex_d2.Thm_UpperTheory_N_Num_split_arith
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_33.hex_2c.Thm_Formalism_MainNotions_LargeLevelLemmas_vdel_le
import Theorems.hex_10.hex_94.Thm_UpperTheory_N_Num_ranks


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {D : D7}
namespace UpperTheory.N.Num
theorem _root_.solution (i : D.nd.Loc) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
    (dc : TruncatedSeriesCountingIdentities.Decl D i) (e' : ℕ) (c0 : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (cB : ℕ) {c y Λ : ℝ} (hc : 1 ≤ c)
    (hs : (D.nd.s0 i : ℝ) + 1 ≤ Λ) (he : (e' : ℝ) ≤ c * y)
    (hc0 : ∀ u ∈ dc.col, (c0 u : ℝ) ≤ c * D.R.f * D.R.nV * Λ)
    (hW : ∀ u ∈ dc.col, (Br.h0W i u ρ π : ℝ) ≤ c * D.R.r * D.R.f * D.R.nV * Λ)
    (hB : (cB : ℝ) ≤ c * D.R.t * D.R.f * D.R.nV * Λ) (hh : (h0 D.nd i dc.col : ℝ) ≤ c * Λ) :
    (EmbeddingTypes.boundSplit i ρ π dc e' c0 cB : ℝ) ≤
      (Br.sPi D.loc D.nbr i ρ π : ℝ) +
        (6 * c * D.R.f * D.R.m * y + 30 * c * (D.R.f : ℝ) ^ 2 * (D.R.t : ℝ) ^ 2 * D.R.nV * Λ) +
        ((∑ e ∈ Finset.Ioo 0 D.R.t, D.what₂.shaLen (D.nd.l i) e : ℚ) : ℝ) +
        (padicValNat (D.nd.l i) (hE D.host) : ℝ) +
        (D.R.t : ℝ) * ((∑ v ∈ D.nd.Q i,
          lenUnit (O := D.nd.O i) (D.nd.l i) (D.nd.O i ⧸ Ideal.span {D.nd.zeta i v - 1}) : ℚ) : ℝ) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := ranks D
  have hΛ : 1 ≤ Λ := by have : (0 : ℝ) ≤ D.nd.s0 i := Nat.cast_nonneg _; linarith
  have hrow := sum_locDeg_le i dc.row (fun v hv => (dc.cover v).1 (Or.inl hv))
  have hcol := sum_locDeg_le i dc.col (fun v hv => (dc.cover v).1 (Or.inr hv))
  have hr := card_le_sum_locDeg dc.row
  have hk := card_le_sum_locDeg dc.col
  have hsum : ∑ u ∈ dc.col, ((e' : ℝ) + (locDeg D.host.E u : ℝ) * (D.R.m : ℝ) * ((e' : ℝ) + (D.nd.vdel i : ℝ)) +
        2 * (D.nd.vdel i : ℝ) + (Br.h0W i u ρ π : ℝ) + (locDeg D.host.E u : ℝ) * (D.R.m : ℝ) * (e' : ℝ) +
        (D.R.r : ℝ) * (c0 u : ℝ)) ≤
      (∑ u ∈ dc.col, (locDeg D.host.E u : ℝ)) * ((D.R.m : ℝ) * (2 * (e' : ℝ) + (D.nd.vdel i : ℝ))) +
        (dc.col.card : ℝ) * ((e' : ℝ) + 2 * (D.nd.vdel i : ℝ) + 2 * (c * D.R.r * D.R.f * D.R.nV * Λ)) := by
    rw [Finset.sum_mul, ← nsmul_eq_mul dc.col.card, ← Finset.sum_const, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u hu
    have h4 := mul_le_mul_of_nonneg_left (hc0 u hu) (Nat.cast_nonneg (α := ℝ) D.R.r)
    have h5 := hW u hu
    nlinarith
  have key := split_arith r1 r2 (Nat.cast_nonneg _) r5 (by linarith) (by linarith) hΛ hc
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hcol hrow (Nat.cast_nonneg dc.col.card) (hk.trans hcol)
    (hr.trans hrow) (vdel_nonneg i) (vdel_le i hs) (Nat.cast_nonneg e') he (Nat.cast_nonneg cB) hB hh hsum
  have hrw : ∑ w ∈ dc.row, ((locDeg D.host.E w : ℝ) + 2) * (cB : ℝ) =
      ((∑ w ∈ dc.row, (locDeg D.host.E w : ℝ)) + 2 * (dc.row.card : ℝ)) * (cB : ℝ) := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  unfold EmbeddingTypes.boundSplit
  push_cast at key ⊢
  rw [hrw]
  linarith
end UpperTheory.N.Num
