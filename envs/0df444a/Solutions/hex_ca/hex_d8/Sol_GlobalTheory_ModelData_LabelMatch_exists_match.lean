-- Prove2me | solution 1 for GlobalTheory.ModelData.LabelMatch.exists_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:54:39.670878+00:00
-- url     : https://prove2.me/submissions/3799d4d8-0225-4453-8065-4cefc3d1cd5c

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemsProportionalSeriesMatchTorsio
import Theorems.hex_1e.hex_ab.Thm_GlobalTheory_ModelData_LabelMatch_qEq_mul
import Theorems.hex_4b.hex_ff.Thm_GlobalTheory_ModelData_LabelMatch_tx_congr
import Theorems.hex_8e.hex_d2.Thm_GlobalTheory_ModelData_LabelMatch_wp_congr
import Theorems.hex_5b.hex_48.Thm_GlobalTheory_ModelData_LabelMatch_lab_incl
import Theorems.hex_ca.hex_93.Thm_GlobalTheory_ModelData_LabelMatch_zeta_shift
import Theorems.hex_e0.hex_97.Thm_GlobalTheory_ModelData_LabelMatch_zeta_tower
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_65.hex_25.Thm_GlobalTheory_Ex_NumD_qEq_equivalence
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
open GlobalTheory GlobalTheory.ModelData GlobalTheory.ModelData.LabelMatch
namespace GlobalTheory.ModelData.LabelMatch
theorem _root_.solution : ∀ (C : Type) [NormedField C] (N N' : NumD C) (La : Type) [AddCommGroup La] (EF : LinearMap.BilinForm ℤ La) (ζ ζ' : ℕ → Cˣ) (lab : ∀ k : ℕ, La → N.QT k) (lab' : ∀ k : ℕ, La → N'.QT k) (n : ℕ), n.Prime → Odd n → (∀ (k : ℕ) (x : La), 0 < k → k • x = 0 → x = 0) → Labels N EF ζ lab → Labels N' EF ζ' lab' → (∀ k m, 0 < k → 0 < m → ζ (k * m) ^ m = ζ k) → (∀ k m, 0 < k → 0 < m → ζ' (k * m) ^ m = ζ' k) → (∀ j, ζ' (n ^ j) = ζ (n ^ j)) → ∀ c₀ : C, c₀ ≠ 0 → (∀ j x, N'.tx (n ^ j) (lab' _ x) = c₀ * N.tx (n ^ j) (lab _ x)) → ∃ mt : GlobalTheory.Ex.Match N N' n, ∀ j p p', mt.r (n ^ j) p p' ↔ ∃ x, N.QEq (lab _ x) p ∧ N'.QEq (lab' _ x) p' := by
  intro C _ N N' La _ EF ζ ζ' lab lab' n _ hn _ H H' hζ hζ' hζn c₀ hc htx
  have E := N.qEq_equivalence
  have E' := N'.qEq_equivalence
  have hpos : ∀ j, 0 < n ^ j := fun j => pow_pos hn.pos j
  have tr : ∀ k, 0 < k → ∀ a b, N.QEq (lab k a) (lab k b) ↔ N'.QEq (lab' k a) (lab' k b) := fun k hk a b =>
    (H.2.1 k hk a b).trans (H'.2.1 k hk a b).symm
  refine ⟨{
    r := fun k p p' => 0 < k ∧ ∃ x, N.QEq (lab k x) p ∧ N'.QEq (lab' k x) p' ∧ ∀ y, ζ' k ^ EF x y = ζ k ^ EF x y
    tot := fun j p => ?_
    cotot := fun j p' => ?_
    mul := ?_
    eqv := ?_
    inj := ?_
    incl := ?_
    wp := ?_
    c₀ := c₀
    c₀_ne := hc
    tx := ?_ }, fun j p p' => ⟨fun ⟨_, x, a, b, _⟩ => ⟨x, a, b⟩,
      fun ⟨x, a, b⟩ => ⟨hpos j, x, a, b, fun y => by rw [hζn]⟩⟩⟩
  · obtain ⟨x, hx⟩ := H.2.2.1 _ (hpos j) p
    exact ⟨_, hpos j, x, hx, (E' _).refl _, fun y => by rw [hζn]⟩
  · obtain ⟨x, hx⟩ := H'.2.2.1 _ (hpos j) p'
    exact ⟨_, hpos j, x, (E _).refl _, hx, fun y => by rw [hζn]⟩
  · rintro k p q p' q' ⟨hk, x, a, b, c⟩ ⟨-, y, a', b', c'⟩
    refine ⟨hk, x + y, (E _).trans ((E _).symm (H.1 k hk x y)) (qEq_mul a a'),
      (E' _).trans ((E' _).symm (H'.1 k hk x y)) (qEq_mul b b'), fun w => ?_⟩
    rw [map_add, LinearMap.add_apply, zpow_add, zpow_add, c, c']
  · rintro k p q p' q' ⟨hk, x, a, b, c⟩ h
    refine ⟨?_, fun h' => ⟨hk, x, (E _).trans a h, (E' _).trans b h', c⟩⟩
    rintro ⟨-, y, a', b', -⟩
    exact (E' _).trans ((E' _).symm b) ((E' _).trans
      ((tr k hk x y).1 ((E _).trans a ((E _).trans h ((E _).symm a')))) b')
  · rintro k p q p' ⟨hk, x, a, b, -⟩ ⟨-, y, a', b', -⟩
    exact (E _).trans ((E _).symm a) ((E _).trans ((tr k hk x y).2 ((E' _).trans b ((E' _).symm b'))) a')
  · intro k k' p p' q q' hk' a b c d
    have hk0 : 0 < k' := Nat.pos_of_ne_zero hk'
    constructor
    · rintro ⟨hk, x, h1, h2, h3⟩
      refine ⟨Nat.mul_pos hk hk0, k' • x, (lab_incl H hk hk' x p q a b).1 h1,
        (lab_incl H' hk hk' x p' q' c d).1 h2, fun y => ?_⟩
      rw [zeta_tower (hζ k k' hk hk0), zeta_tower (hζ' k k' hk hk0), h3]
    · rintro ⟨hkk, y, h1, h2, h3⟩
      have hk : 0 < k := Nat.pos_of_mul_pos_right hkk
      obtain ⟨x, hx⟩ := H.2.2.1 k hk p
      have h4 : N.QEq (lab _ y) (lab (k * k') (k' • x)) :=
        (E _).trans h1 ((E _).symm ((lab_incl H hk hk' x p q a b).1 hx))
      refine ⟨hk, x, hx, (lab_incl H' hk hk' x p' q' c d).2
        ((E' _).trans ((E' _).symm ((tr _ hkk _ _).1 h4)) h2), fun w => ?_⟩
      obtain ⟨e, rfl⟩ := (H.2.1 _ hkk _ _).1 h4
      have := h3 w
      rwa [zeta_shift H hkk, zeta_shift H' hkk, zeta_tower (hζ k k' hk hk0), zeta_tower (hζ' k k' hk hk0)] at this
  · rintro k p q p' q' ⟨hk, x, a, b, c⟩ ⟨-, y, a', b', -⟩
    rw [← wp_congr a a', ← wp_congr b b', H.2.2.2.2 k hk, H'.2.2.2.2 k hk, c]
  · rintro j p p' ⟨-, x, a, b, -⟩
    rw [tx_congr hn.pow a, tx_congr hn.pow b, htx]
end GlobalTheory.ModelData.LabelMatch
