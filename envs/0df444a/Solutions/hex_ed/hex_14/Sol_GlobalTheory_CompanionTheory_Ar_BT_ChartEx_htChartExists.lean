-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.ChartEx.htChartExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:50:23.021377+00:00
-- url     : https://prove2.me/submissions/696b45dc-0215-4efa-939e-ed6518f5beb9

import Mathlib
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_4c.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalMulStatement
import Definitions.hex_25.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateLatticeBaseChangePairingStatement
import Definitions.hex_63.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsHodgeTateFunctionalStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_b9.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalEndomorphismStatement
import Definitions.hex_c5.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalUniqueStatement
import Definitions.hex_6f.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HTChartExistsHolds
import Theorems.hex_d6.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_BT_ChartEx_charOf_apply
import Theorems.hex_e2.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_BT_ChartEx_charOf_eq_iff
import Theorems.hex_06.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_BT_ChartEx_charOf_add
import Theorems.hex_5f.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_BT_ChartEx_charOf_zero
import Theorems.hex_9a.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_BT_ChartEx_charOf_neg
import Theorems.hex_d2.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_BT_ChartEx_mulMap_apply
import Theorems.hex_2b.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_BT_ChartEx_dualAct_apply
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_06.hex_61.Thm_GlobalTheory_CompanionTheory_Relay_exists_hodge_tate_functional
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_fa.hex_b5.Thm_GlobalTheory_T_exists_hodge_tate_functional
import Theorems.hex_81.hex_67.Thm_GlobalTheory_T_hodge_tate_functional_endomorphism
import Theorems.hex_7e.hex_a1.Thm_GlobalTheory_T_hodge_tate_functional_mul
import Theorems.hex_c5.hex_05.Thm_GlobalTheory_T_hodge_tate_functional_unique_mod_smul
import Theorems.hex_ab.hex_a4.Thm_GlobalTheory_T_hodge_tate_lattice_base_change_pairing
import Theorems.hex_49.hex_da.Thm_GlobalTheory_T_lie_model_finite_base_change
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.ChartEx
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
namespace GlobalTheory.CompanionTheory.Ar.BT.ChartEx
theorem _root_.solution : HTChartExists := by
  intro R K _ _ _ _ _ _ _ _ E _ _ c p n N _ T _ _ Γ S G _ _ x i hTor hSm act hmon L _ _ M ρ hρ Ω _ _ _ _ j hj
    π hπ hker hact ζ hζ e halt hadj hsurj hinj
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hpn : ((p ^ n : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  haveI : Smooth G.hom := hSm
  obtain ⟨hfin, hproj, -⟩ := GlobalTheory.T.lie_model_finite_base_change S G R x L M

  have hex : ∀ χ : T →* Rˣ, ∃ w, Γ.IsHT i M (p ^ n) χ w := fun χ =>
    GlobalTheory.T.exists_hodge_tate_functional R T Γ S G x (p ^ n) i hTor hSm L M χ
  have hadd : ∀ (χ χ' : T →* Rˣ) (w w' : Module.Dual R L), Γ.IsHT i M (p ^ n) χ w → Γ.IsHT i M (p ^ n) χ' w' →
      Γ.IsHT i M (p ^ n) (χ * χ') (w + w') := fun χ χ' w w' =>
    GlobalTheory.T.hodge_tate_functional_mul R T Γ S G x (p ^ n) i hTor L M χ χ' w w'
  have huniq : ∀ (χ : T →* Rˣ) (w w' : Module.Dual R L), Γ.IsHT i M (p ^ n) χ w →
      (Γ.IsHT i M (p ^ n) χ w' ↔ ∃ u : Module.Dual R L, w' = w + (p ^ n) • u) := fun χ w w' =>
    GlobalTheory.T.hodge_tate_functional_unique_mod_smul R T Γ S G x (p ^ n) i hTor hSm hpn L M χ w w'
  have hzero : Γ.IsHT i M (p ^ n) 1 0 := by
    obtain ⟨w, hw⟩ := hex 1
    have h2 := hadd 1 1 w w hw hw
    rw [_root_.mul_one] at h2
    obtain ⟨u, hu⟩ := (huniq 1 w (w + w) hw).1 h2
    refine (huniq 1 w 0 hw).2 ⟨-u, ?_⟩
    have : w = (p ^ n) • u := add_left_cancel hu
    rw [smul_neg, this, add_neg_cancel]
  have hneg : ∀ (χ : T →* Rˣ) (w : Module.Dual R L), Γ.IsHT i M (p ^ n) χ w → Γ.IsHT i M (p ^ n) χ⁻¹ (-w) := by
    intro χ w hw
    obtain ⟨w', hw'⟩ := hex χ⁻¹
    have h2 := hadd χ χ⁻¹ w w' hw hw'
    rw [_root_.mul_inv_cancel] at h2
    obtain ⟨u, hu⟩ := (huniq 1 0 (w + w') hzero).1 h2
    refine (huniq χ⁻¹ w' (-w) hw').2 ⟨-u, ?_⟩
    rw [zero_add] at hu
    rw [smul_neg, ← hu]
    abel

  let χ := charOf (p ^ n) ζ hζ π hπ hker e
  obtain ⟨b⟩ : Nonempty (Module.Basis (Module.Free.ChooseBasisIndex ℤ (Fin N → 𝓞 E)) ℤ (Fin N → 𝓞 E)) :=
    ⟨Module.Free.chooseBasis ℤ (Fin N → 𝓞 E)⟩
  choose wb hwb using fun k => hex (χ (b k))
  let h : (Fin N → 𝓞 E) →+ Module.Dual R L := (b.constr ℤ wb).toAddMonoidHom
  have hh : ∀ y, Γ.IsHT i M (p ^ n) (χ y) (h y) := by
    intro y
    have hy : y ∈ (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
      rw [Submodule.mem_toAddSubgroup, b.span_eq]; exact Submodule.mem_top
    rw [Submodule.span_int_eq_addSubgroupClosure] at hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      have : h (b k) = wb k := by simp [h, Module.Basis.constr_basis]
      rw [this]; exact hwb k
    | zero => rw [map_zero, show χ 0 = 1 from charOf_zero _ _ _ _ _ _ _]; exact hzero
    | add y y' _ _ h1 h2 =>
      rw [map_add, show χ (y + y') = χ y * χ y' from charOf_add _ _ _ _ _ _ _ y y']; exact hadd _ _ _ _ h1 h2
    | neg y _ h1 => rw [map_neg, show χ (-y) = (χ y)⁻¹ from charOf_neg _ _ _ _ _ _ _ y]; exact hneg _ _ h1

  have hlin : ∀ (a : 𝓞 E) y, ∃ u, h (a • y) = dualAct ρ (RingOfIntegers.mapRingEquiv c) a (h y) + (p ^ n) • u := by
    intro a y
    have hαc : χ (a • y) = (χ y).comp (mulMap (p ^ n) π hπ hker (RingOfIntegers.mapRingEquiv c a)) :=
      charOf_eq_iff π hπ _ _ fun z => by
        rw [MonoidHom.comp_apply, mulMap_apply, charOf_apply, charOf_apply, hadj]
    have hαpt : ∀ t, (Γ.pt (mulMap (p ^ n) π hπ hker (RingOfIntegers.mapRingEquiv c a) t)).left ≫ i =
        (Γ.pt t).left ≫ i ≫ (act (RingOfIntegers.mapRingEquiv c a)).left := by
      intro t
      obtain ⟨z, rfl⟩ := hπ t
      have := mulMap_apply (p ^ n) π hπ hker (RingOfIntegers.mapRingEquiv c a) (Multiplicative.toAdd z)
      rw [ofAdd_toAdd] at this
      rw [this]
      exact hact _ _
    haveI := hmon (RingOfIntegers.mapRingEquiv c a)
    have h1 : Γ.IsHT i M (p ^ n) (χ (a • y)) (dualAct ρ (RingOfIntegers.mapRingEquiv c) a (h y)) := by
      rw [hαc, dualAct_apply]
      exact GlobalTheory.T.hodge_tate_functional_endomorphism R T Γ S G x (p ^ n) i hTor L M (act (RingOfIntegers.mapRingEquiv c a)) _
        (ρ (RingOfIntegers.mapRingEquiv c a)) hαpt (hρ _) (χ y) (h y) (hh y)
    obtain ⟨u, hu⟩ := (huniq _ _ _ (hh (a • y))).1 h1
    refine ⟨-u, ?_⟩
    rw [hu, smul_neg, add_neg_cancel_right]
  obtain ⟨D, hDom, hDe, hDh, hDρ⟩ := GlobalTheory.T.hodge_tate_lattice_base_change_pairing R K E c p n N (Module.Dual R L) Ω j hj
    (dualAct ρ (RingOfIntegers.mapRingEquiv c)) e h halt hadj hsurj hinj hlin
  refine ⟨D, hDe, hDom, fun a w => ?_, fun y => ⟨χ y, h y, fun z => ?_, hDh y, hh y⟩⟩
  · rw [hDρ]; rfl
  · rw [hDe]; exact charOf_apply _ _ _ _ _ _ _ _ _
end GlobalTheory.CompanionTheory.Ar.BT.ChartEx
