-- Prove2me | solution 1 for HostParam.Seam.anyFrame_window
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:12:50.589879+00:00
-- url     : https://prove2.me/submissions/dc2aa6a1-3df3-474f-ad72-bd30c950372e

import Definitions.hex_e6.hex_97.Def_Development_AutomorphicArithmetic_CoprimeRanks_OfPInjective
import Definitions.hex_43.hex_e6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyLevel
import Definitions.hex_86.hex_4c.Def_Development_AutomorphicArithmetic_CoprimeRanks_AnyFramewindow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_3b.hex_1c.Thm_Formalism_FrobeniusOrbits_hcl_eq_hcl_iff
import Theorems.hex_79.hex_57.Thm_Formalism_FrobeniusOrbits_hostGroup
import Theorems.hex_f2.hex_31.Thm_Formalism_HC_D7_ord_eq
import Theorems.hex_33.hex_0f.Thm_Formalism_HC_EvenData_exact
import Theorems.hex_08.hex_d7.Thm_Formalism_HC_EvenData_ord_eq
import Theorems.hex_61.hex_4f.Thm_Formalism_HC_EvenGrp_card_B
import Theorems.hex_bf.hex_b6.Thm_Formalism_HC_EvenGrp_exact
import Theorems.hex_1a.hex_3a.Thm_Formalism_HC_Frame_hostGroup
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e2.hex_fa.Thm_Formalism_HC_Frame_two_pow_le_ord
import Theorems.hex_bc.hex_b4.Thm_Formalism_HC_ModData_exact
import Theorems.hex_ef.hex_30.Thm_Formalism_HC_ModData_ord_eq
import Theorems.hex_45.hex_63.Thm_Formalism_TwoAdicCyclotomicDecomposition_ModelEmbedding_unitsMap_neg_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
open NumberField Formalism.HC Formalism.FrobeniusOrbits
namespace HostParam.Seam
private theorem ord_eq_mul (D : ModData) : D.frame.ord = Nat.card (D.cl.ker.map D.ξ) * 2 ^ D.e := by
  have h1 : Nat.card D.p1.ker = Nat.card (D.cl.ker.map D.ξ) := by
    refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨D.p2 x.1, ?_⟩) ⟨fun x y h => ?_, ?_⟩)
    · obtain ⟨⟨_, u, rfl⟩, hx⟩ := x
      exact ⟨u, hx, rfl⟩
    · have h2 : D.p2 x.1 = D.p2 y.1 := congrArg Subtype.val h
      have h3 : D.p1 x.1 = D.p1 y.1 := (x.2 : D.p1 x.1 = 1).trans (y.2 : D.p1 y.1 = 1).symm
      exact Subtype.ext (Subtype.ext (Prod.ext h3 h2))
    · rintro ⟨_, u, hu, rfl⟩
      exact ⟨⟨D.eta.rangeRestrict u, hu⟩, rfl⟩
  rw [D.ord_eq, ← h1, ← Subgroup.card_mul_index D.p1.ker, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr D.projection_surjective, Subgroup.card_top, (hostGroup D.e).2.2.2.2.2.2.1]
private theorem cl_eq_one_iff (D : ModData) (u : (ZMod D.m)ˣ) :
    D.cl u = 1 ↔ ZMod.unitsMap D.tower u = 1 ∨ ZMod.unitsMap D.tower u = -1 :=
  hcl_eq_hcl_iff (e := D.e) (u := ZMod.unitsMap D.tower u) (v := 1)
private theorem unitsMap_unitsMap {a b c : ℕ} (h1 : a ∣ b) (h2 : b ∣ c) (u : (ZMod c)ˣ) :
    ZMod.unitsMap h1 (ZMod.unitsMap h2 u) = ZMod.unitsMap (h1.trans h2) u := by
  rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp]
private theorem step {M : ℕ} [NeZero M] (Ξ : Subgroup (DirichletCharacter ℂ M)) (e : ℕ) (b : EvenGrp.B Ξ)
    (hb : b ∈ (AnyGrp.data Ξ (e + 1)).cl.ker.map (AnyGrp.data Ξ (e + 1)).ξ) :
    b ∈ (AnyGrp.data Ξ e).cl.ker.map (AnyGrp.data Ξ e).ξ := by
  obtain ⟨v, hv, rfl⟩ := hb
  obtain ⟨u, rfl⟩ := ZMod.unitsMap_surjective (EvenGrp.QS_dvd Ξ (e + 1)) v
  have hp : 2 ^ (e + 2) ∣ 2 ^ (e + 1 + 2) := pow_dvd_pow 2 (by omega)
  have hd : Nat.lcm (2 ^ (e + 2)) M ∣ Nat.lcm (2 ^ (e + 1 + 2)) M :=
    Nat.lcm_dvd (hp.trans (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _)
  refine ⟨ZMod.unitsMap (EvenGrp.QS_dvd Ξ e) (ZMod.unitsMap hd u), ?_, ?_⟩
  · have h1 := (cl_eq_one_iff (AnyGrp.data Ξ (e + 1)) _).mp hv
    refine (cl_eq_one_iff (AnyGrp.data Ξ e) _).mpr ?_
    have h2 : ZMod.unitsMap (EvenGrp.good_QS Ξ e).2.1 (ZMod.unitsMap (EvenGrp.QS_dvd Ξ e) (ZMod.unitsMap hd u)) =
        ZMod.unitsMap hp (ZMod.unitsMap (EvenGrp.good_QS Ξ (e + 1)).2.1 (ZMod.unitsMap (EvenGrp.QS_dvd Ξ (e + 1)) u)) := by
      simp only [unitsMap_unitsMap]
    rcases h1 with h1 | h1
    · exact Or.inl (h2.trans ((congrArg (ZMod.unitsMap hp) h1).trans (map_one _)))
    · exact Or.inr (h2.trans ((congrArg (ZMod.unitsMap hp) h1).trans (D7.unitsMap_neg_one hp)))
  · refine (EvenGrp.xi_unitsMap Ξ e _).trans (Eq.trans ?_ (EvenGrp.xi_unitsMap Ξ (e + 1) u).symm)
    simp only [EvenGrp.xiW, MonoidHom.comp_apply, unitsMap_unitsMap]
private theorem ord_succ_le {M : ℕ} [NeZero M] (Ξ : Subgroup (DirichletCharacter ℂ M)) (e : ℕ) :
    (AnyGrp.frame Ξ (e + 1)).ord ≤ 2 * (AnyGrp.frame Ξ e).ord := by
  let U : ℕ → Subgroup (EvenGrp.B Ξ) := fun e => (AnyGrp.data Ξ e).cl.ker.map (AnyGrp.data Ξ e).ξ
  have h0 : (AnyGrp.frame Ξ e).ord = Nat.card (U e) * 2 ^ e := ord_eq_mul (AnyGrp.data Ξ e)
  have h1 : (AnyGrp.frame Ξ (e + 1)).ord = Nat.card (U (e + 1)) * 2 ^ (e + 1) := ord_eq_mul (AnyGrp.data Ξ (e + 1))
  have h2 : Nat.card (U (e + 1)) ≤ Nat.card (U e) := Subgroup.card_le_of_le fun b hb => step Ξ e b hb
  rw [h0, h1]
  calc Nat.card (U (e + 1)) * 2 ^ (e + 1) ≤ Nat.card (U e) * 2 ^ (e + 1) := Nat.mul_le_mul_right _ h2
    _ = _ := by ring
private theorem ord_le {M : ℕ} [NeZero M] (Ξ : Subgroup (DirichletCharacter ℂ M)) (e : ℕ) :
    (AnyGrp.frame Ξ e).ord ≤ Nat.card Ξ * 2 ^ e := by
  let U : Subgroup (EvenGrp.B Ξ) := (AnyGrp.data Ξ e).cl.ker.map (AnyGrp.data Ξ e).ξ
  have h0 : (AnyGrp.frame Ξ e).ord = Nat.card U * 2 ^ e := ord_eq_mul (AnyGrp.data Ξ e)
  rw [h0, ← EvenGrp.card_B]
  exact Nat.mul_le_mul_right _ (Subgroup.card_le_card_group _)
end HostParam.Seam
end

set_option autoImplicit false
open NumberField Formalism.HC Formalism.FrobeniusOrbits
open HostParam HostParam.Seam
namespace HostParam.Seam
theorem _root_.solution :
    ∀ {M : ℕ} [NeZero M] (Ξ : Subgroup (DirichletCharacter ℂ M)),
      (∀ e : ℕ, (AnyGrp.frame Ξ (e + 1)).ord ≤ 2 * (AnyGrp.frame Ξ e).ord) ∧
      (∀ (e : ℕ) (hev : ∀ χ ∈ Ξ, χ.Even), (EvenGrp.frame Ξ e hev).ord = (AnyGrp.frame Ξ e).ord) ∧
      ∀ (e₀ : ℕ) (W : ℝ), ((Nat.card Ξ * 2 ^ e₀ : ℕ) : ℝ) ≤ W →
        ∃ e : ℕ, e₀ ≤ e ∧ W ≤ (AnyGrp.frame Ξ e).ord ∧ ((AnyGrp.frame Ξ e).ord : ℝ) ≤ 2 * W := by
  intro M _ Ξ
  refine ⟨ord_succ_le Ξ, fun e hev => ?_, fun e₀ W hW => ?_⟩
  · exact (EvenData.ord_eq _).trans (ModData.ord_eq (AnyGrp.data Ξ e)).symm
  · classical
    have hex : ∃ k : ℕ, W ≤ (AnyGrp.frame Ξ (e₀ + k)).ord := by
      obtain ⟨n, hn⟩ := exists_nat_ge W
      refine ⟨n, hn.trans ?_⟩
      have h2 : 2 ^ (e₀ + n) ≤ (AnyGrp.frame Ξ (e₀ + n)).ord := (AnyGrp.frame Ξ (e₀ + n)).two_pow_le_ord
      have h3 : e₀ + n < 2 ^ (e₀ + n) := Nat.lt_two_pow_self
      exact_mod_cast (by omega : n ≤ (AnyGrp.frame Ξ (e₀ + n)).ord)
    refine ⟨e₀ + Nat.find hex, Nat.le_add_right _ _, Nat.find_spec hex, ?_⟩
    rcases h : Nat.find hex with _ | k
    · have h1 : ((AnyGrp.frame Ξ (e₀ + 0)).ord : ℝ) ≤ ((Nat.card Ξ * 2 ^ e₀ : ℕ) : ℝ) :=
        Nat.cast_le.mpr (ord_le Ξ e₀)
      have h2 : (0 : ℝ) ≤ ((Nat.card Ξ * 2 ^ e₀ : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · have h1 := not_le.mp (Nat.find_min hex (by omega : k < Nat.find hex))
      have h2 : ((AnyGrp.frame Ξ (e₀ + (k + 1))).ord : ℝ) ≤ ((2 * (AnyGrp.frame Ξ (e₀ + k)).ord : ℕ) : ℝ) :=
        Nat.cast_le.mpr (ord_succ_le Ξ (e₀ + k))
      push_cast at h2
      linarith
end HostParam.Seam
