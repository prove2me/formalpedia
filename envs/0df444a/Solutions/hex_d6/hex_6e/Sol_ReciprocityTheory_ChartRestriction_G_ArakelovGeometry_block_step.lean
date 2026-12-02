-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.block_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:43:43.578749+00:00
-- url     : https://prove2.me/submissions/d441c0ce-79f4-49f9-b77b-517b0103cf77

import Definitions.hex_75.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_DimOfMinimal
import Definitions.hex_81.hex_97.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MultAtEqCount
import Theorems.hex_cf.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_le_colon_chain
import Theorems.hex_ba.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_multAt_eq_count
import Theorems.hex_97.hex_e2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_X__ddfde4c79f12
import Theorems.hex_6c.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_exists_primeFiltration_of_isMultiHomogIdeal
import Theorems.hex_1b.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomogIdeal_sup_span
import Theorems.hex_1a.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_lg_chain
import Theorems.hex_c2.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_lg_step
import Theorems.hex_44.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_per_factor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution {L : ℝ} {m p : ℕ} (hp : p.Prime) {W : Ideal (MRing ι)} (hW : IsMultiProjPrime W)
    (hpW : (p : MRing ι) ∈ W)
    (hdim : ringKrullDim (MRing ι ⧸ W) = ((m + 1 + Fintype.card K : ℕ) : WithBot ℕ∞))
    (hR4W : ∀ (a : Fin (m + 1) → K → ℤ) (k : K) (i : ι k), (X ⟨k, i⟩ : MRing ι) ∉ W →
      (a (Fin.last m) = fun k' => if k' = k then 1 else 0) →
      geoNum (m + 1) W a = ∑ᶠ W' ∈ divSupp W (X ⟨k, i⟩),
        (multAt (W ⊔ Ideal.span {(X ⟨k, i⟩ : MRing ι)}) W' : ℤ) * geoNum m W' (Fin.init a))
    (IH : ∀ W' : Ideal (MRing ι), IsMultiProjPrime W' → (p : MRing ι) ∈ W' →
      ringKrullDim (MRing ι ⧸ W') = ((m + Fintype.card K : ℕ) : WithBot ℕ∞) →
      HAsymp L m W' ∧ SymmAt m W')
    (b : K) :
    ∃ (a₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a : K → ℕ, (∀ k, a₀ ≤ a k) →
      |lg W a - lg W (a - Pi.single b 1) -
          L * (geoNum (m + 1) W (Fin.snoc (fun _ k => (a k : ℤ)) (uv b)) : ℝ) / m.factorial| ≤
        C * m * ((tdeg a : ℝ) + 1) ^ (m - 1) := by
  classical
  obtain ⟨hWp, hWm, hWr⟩ := hW
  obtain ⟨i, hi⟩ := hWr b
  set s : MRing ι := X ⟨b, i⟩ with hsdef
  have hs : IsMultiHomog s (Pi.single b 1) := isMultiHomog_X' b i
  set J := W ⊔ Ideal.span {s} with hJdef
  have hJ : IsMultiHomogIdeal J := isMultiHomogIdeal_sup_span hWm hs
  obtain ⟨N, F, f, c, q, h0, hlast, hj⟩ := exists_primeFiltration_of_isMultiHomogIdeal J hJ
  have hJq : ∀ j, J ≤ q j := le_colon_chain h0 fun j => ⟨(hj j).2.1, (hj j).2.2.2.2⟩
  have hFm : IsMultiHomogIdeal (F 0) := h0 ▸ hJ
  choose a0 C hC hb using fun j => per_factor (L := L) hp hWm hpW hdim hs hi IH (hj j).2.2.1
    (hj j).2.2.2.1 (hJq j) (c j)
  refine ⟨1 + ∑ j, a0 j + ∑ j, tdeg (c j), ∑ j, C j, Finset.sum_nonneg fun j _ => hC j,
    fun a ha => ?_⟩
  have ha0 : ∀ j k, a0 j ≤ a k := fun j k => by
    have h1 : a0 j ≤ ∑ j, a0 j := Finset.single_le_sum (f := a0) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    have := ha k
    omega
  have hca : ∀ j k, c j k ≤ a k := fun j k => by
    have h1 : c j k ≤ tdeg (c j) := Finset.single_le_sum (f := c j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
    have h2 : tdeg (c j) ≤ ∑ j, tdeg (c j) := Finset.single_le_sum (f := fun j => tdeg (c j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have := ha k
    omega
  have hb1 : ∀ k, (Pi.single b 1 : K → ℕ) k ≤ a k := fun k => by
    have := ha k
    by_cases hk : k = b
    · subst hk; simp; omega
    · simp [Pi.single_apply, hk]
  have hstep := lg_step hWm hs (q := W)
    (fun g => ⟨fun h => W.mul_mem_right _ h, fun h => (hWp.mem_or_mem h).resolve_right hi⟩)
    hb1 hp.pos hpW
  have hch := lg_chain a hFm hlast (fun j => ⟨(hj j).1, (hj j).2.1, (hj j).2.2.2.2⟩) hca hp.pos
    (fun j => hJq j (Ideal.mem_sup_left hpW))
  rw [h0] at hch
  have hfin := divSupp_finite W s
  have hsum : L * (geoNum (m + 1) W (Fin.snoc (fun _ k => (a k : ℤ)) (uv b)) : ℝ) / m.factorial =
      ∑ j, (if q j ∈ divSupp W s then appr L m (q j) a else 0) := by
    rw [hR4W _ b i hi (by funext k'; simp [uv, Pi.single_apply]), Fin.init_snoc,
      finsum_mem_eq_finite_toFinset_sum _ hfin]
    have hcount : ∀ W' ∈ hfin.toFinset, multAt J W' = ∑ j, if q j = W' then 1 else 0 :=
      fun W' hW' => multAt_eq_count h0 hlast (fun j => ⟨(hj j).2.1, (hj j).2.2.1, (hj j).2.2.2.2⟩)
        ((Set.Finite.mem_toFinset hfin).mp hW').1
    rw [Finset.sum_congr rfl fun W' hW' => by rw [hcount W' hW']]
    push_cast
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Set.Finite.mem_toFinset, appr]
    split_ifs <;> simp
  rw [hsum, hstep, hch, add_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hb j a fun k => ha0 j k)
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
