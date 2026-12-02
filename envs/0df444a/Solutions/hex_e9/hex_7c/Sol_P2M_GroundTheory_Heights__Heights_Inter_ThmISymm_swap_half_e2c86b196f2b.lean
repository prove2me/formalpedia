-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_swap_half_e2c86b196f2b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:46:59.31974+00:00
-- url     : https://prove2.me/submissions/837e8727-5407-4305-a536-d67e25f9fee8

import Mathlib
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_3d.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsWellDefined
import Definitions.hex_ac.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ThmIExistsFamily
import Definitions.hex_80.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChoice
import Definitions.hex_ea.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotLtLtOfMemMinimalPrimes
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_6a.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmISymm
import Theorems.hex_50.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_smooth_snoc_5c463b110c20
import Theorems.hex_1d.hex_22.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_addX_sec_833eae78c407
import Theorems.hex_ec.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_swap_sec_0a1f9b163397
import Theorems.hex_70.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Inter_Choice_exists_form_avoid_26f0ac2ed4c2
import Theorems.hex_4a.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmIExists_isSmoothHerm_segreLine_1e1d36fff7ac
import Theorems.hex_9f.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmIExists_smooth_tensor_f6b0ee1175f1
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.ThmISymm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ)
namespace GroundTheory.Heights₂.Heights.Inter.ThmISymm
theorem _root_.solution (hR : IsRFamily I) (hRS : RPositionAdd.Statement) (hSwap : Swap.Statement)
    {P : Ideal (MRing ι)} {m : ℕ} (hP : IsArithVar P (m + 1 + 1)) {L : Fin m → HermLine ι}
    (hL : ∀ j, IsSmoothHerm (L j)) {X Y : HermLine ι} (hX : IsSmoothHerm X) (hY : IsSmoothHerm Y)
    {y : MRing ι} (hy : IsSectionOn P Y y) :
    I P (m + 1 + 1) (Fin.snoc (Fin.snoc L X) Y) = I P (m + 1 + 1) (Fin.snoc (Fin.snoc L Y) X) := by
  classical
  set S : Set (Ideal (MRing ι)) := insert P (divSupp P y)
  have hS : S.Finite := (divSupp_finite P y).insert P
  have hS' : ∀ W ∈ S, IsMultiProjPrime W := by
    rintro W (rfl | hW)
    · exact hP.2.1
    · by_cases hh : IsHorizontal W
      · exact ((divSuppArith K ι P (m + 1) Y y W hP hy hW).1 hh).2.1
      · exact ((divSuppArith K ι P (m + 1) Y y W hP hy hW).2 hh).1
  obtain ⟨d₀, hd₀⟩ := Choice.exists_form_avoid (R := ℤ) S hS hS'
  set k : ℕ := ThmIExists.shift X + ∑ l, d₀ l
  set HK : HermLine ι := ThmIExists.segreLine k
  have hHK : IsSmoothHerm HK := ThmIExists.isSmoothHerm_segreLine k
  have hle : ∀ l, d₀ l ≤ ∑ l, d₀ l := fun l =>
    Finset.single_le_sum (f := d₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  have habs : ∀ l, (X.a l).natAbs ≤ ThmIExists.shift X := fun l =>
    Finset.single_le_sum (f := fun l => (X.a l).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  have hnn : ∀ l, (d₀ l : ℤ) ≤ X.a l + k := fun l => by
    have h1 := hle l
    have h2 := habs l
    omega
  set b : K → ℕ := fun l => (X.a l + k).toNat
  have hb : ∀ l, (b l : ℤ) = X.a l + k := fun l => Int.toNat_of_nonneg (le_trans (by positivity) (hnn l))
  obtain ⟨x, hxh, hxS⟩ := hd₀ b (fun l => by have h := hnn l; rw [← hb l] at h; exact_mod_cast h)
  obtain ⟨x', hx'h, hx'S⟩ := hd₀ (fun _ => k) (fun l => le_add_left (hle l))
  have hxs : IsSectionOn P (X.tensor HK) x :=
    ⟨b, fun l => by rw [hb l]; rfl, hxh, hxS P (Set.mem_insert _ _)⟩
  have hx's : IsSectionOn P HK x' := ⟨fun _ => k, fun _ => rfl, hx'h, hx'S P (Set.mem_insert _ _)⟩
  have hd : ∀ t : MRing ι, (∀ W ∈ S, t ∉ W) → ∀ W, W ∈ divSupp P y → W ∉ divSupp P t :=
    fun t ht W hW hWt =>
      ht W (Set.mem_insert_of_mem _ hW) (hWt.1.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self t)))
  have e1 := addX_sec I hR hRS hP hL hX hHK hY hy
  have e2 := swap_sec I hR hSwap hP hL (ThmIExists.smooth_tensor hX hHK) hY hxs hy (hd x hxS)
  have e3 := swap_sec I hR hSwap hP hL hHK hY hx's hy (hd x' hx'S)
  have e4 := hR.1 P (m + 1) (Fin.snoc L Y) X HK hP (smooth_snoc hL hY) hX hHK
  linarith
end GroundTheory.Heights₂.Heights.Inter.ThmISymm
