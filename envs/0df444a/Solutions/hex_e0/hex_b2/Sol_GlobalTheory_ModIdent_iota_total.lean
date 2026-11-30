-- Prove2me | solution 1 for GlobalTheory.ModIdent.iota_total
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:43:50.552065+00:00
-- url     : https://prove2.me/submissions/d742adab-a38f-4f9e-8045-4a2625c1a176

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_60.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIota
import Theorems.hex_c3.hex_e8.Thm_GlobalTheory_ModIdent_orth_symm
import Theorems.hex_79.hex_b9.Thm_GlobalTheory_ModIdent_X_iso
import Theorems.hex_df.hex_03.Thm_GlobalTheory_ModIdent_pairing_isotropicSpan_lastVector
import Theorems.hex_54.hex_d3.Thm_GlobalTheory_ModIdent_e_mem_Xa
import Theorems.hex_10.hex_39.Thm_GlobalTheory_ModIdent_isotropicSpan_le_jointSpan_left
import Theorems.hex_0d.hex_93.Thm_GlobalTheory_ModIdent_lastVector_mem_jointSpan_left
import Theorems.hex_a5.hex_b0.Thm_GlobalTheory_ModIdent_mem_smulLat
import Theorems.hex_ec.hex_15.Thm_GlobalTheory_ModIdent_gsmul_mem
import Theorems.hex_16.hex_4b.Thm_GlobalTheory_ModIdent_mem_perp_lattice_flag_iff
import Theorems.hex_f4.hex_85.Thm_GlobalTheory_ModIdent_mem_iota
import Theorems.hex_94.hex_ea.Thm_GlobalTheory_ModIdent_integral_of_unimod
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_fe.Thm_Formalism_HermitianLatticeCounting_P_X_iso
import Theorems.hex_2b.hex_98.Thm_Formalism_HermitianLatticeCounting_P_e_mem_Xa
import Theorems.hex_46.hex_8f.Thm_Formalism_HermitianLatticeCounting_P_isotropicSpan_le_jointSpan_left
import Theorems.hex_8e.hex_08.Thm_Formalism_HermitianLatticeCounting_P_lastVector_mem_jointSpan_left
import Theorems.hex_74.hex_c3.Thm_Formalism_HermitianLatticeCounting_P_pairing_isotropicSpan_lastVector
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bd.hex_35.Thm_GlobalTheory_HermLat_isLatMod_top_bot_iff
import Theorems.hex_5e.hex_7d.Thm_GlobalTheory_UnimodQuot_exists_lattice_rep
import Theorems.hex_96.hex_63.Thm_GlobalTheory_UnimodQuot_exists_smul_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.ModIdent
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
namespace GlobalTheory.ModIdent
theorem _root_.solution [FiniteDimensional K V] {F F' : FlagD H r} {Λ : Submodule (𝓞 K) V} {g : ℕ} (hg : 1 ≤ g)
    (hU : IsUnimod H Λ) (h : IsAdm F' F Λ (g : 𝓞 K))
    (hlift : ∀ w : V, (∀ a : Fin (r + 1), H.B (F.e a) w = 0) → ∃ x ∈ F.X, ∀ v ∈ V0 F F', H.B v (w - x) = 0)
    {y' : V} (hy' : y' ∈ flagPairDefinitePartLattice F' F Λ) : ∃ y, (y', y) ∈ iotaGraph F F' Λ (g : 𝓞 K) := by
  have hg0 : (g : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨hperp, l', hl', hx'⟩ := (mem_perp_lattice_flag_iff F' F Λ y').1 hy'
  let S : Submodule K V := F.X ⊔ Submodule.span K {F.z}
  have hdiv : ∀ x : ↥(Λ ⊓ rs (𝓞 K) S), IsIntegral ℤ ((g : K)⁻¹ * H.B x l') := by
    rintro ⟨x, hxΛ, hxS⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hxS
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
    obtain ⟨x', -, h1, h2⟩ := h (Fin.last r) t _ hxΛ (by
      show u + t • F.z - t • F.z ∈ F.X
      simpa using hu)
    obtain ⟨n, hn, hxn⟩ := (mem_smulLat g Λ _).1 h2
    have h1' : x' - t • F'.z ∈ F'.X := h1
    have a1 := orth_symm (hperp _ (isotropicSpan_le_jointSpan_left F' F h1'))
    have a2 := orth_symm (hperp _ (lastVector_mem_jointSpan_left F' F))
    have a3 := X_iso F' h1' hx'
    have a4 := orth_symm (pairing_isotropicSpan_lastVector F' hx')
    have a5 : H.B (x' - (u + t • F.z)) l' = g * H.B n l' := by rw [hxn]; simp
    obtain ⟨c, hc⟩ := integral_of_unimod hU hn hl'
    have : (g : K)⁻¹ * H.B (u + t • F.z) l' = ((-c : 𝓞 K) : K) := by
      rw [inv_mul_eq_iff_eq_mul₀ hg0]
      change _ = (g : K) * (-(c : K))
      rw [hc]
      simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at a1 a3 a4 a5
      linear_combination a1 - a3 - a5 + t * a2 - t * a4
    show IsIntegral ℤ ((g : K)⁻¹ * H.B (u + t • F.z) l')
    rw [this]
    exact (-c).isIntegral_coe
  let φ : ↥(Λ ⊓ rs (𝓞 K) S) →ₗ[𝓞 K] 𝓞 K :=
    { toFun := fun x => ⟨(g : K)⁻¹ * H.B x l', hdiv x⟩
      map_add' := fun a b => by
        apply RingOfIntegers.ext
        show (g : K)⁻¹ * H.B ((a : V) + b) l' = (g : K)⁻¹ * H.B a l' + (g : K)⁻¹ * H.B b l'
        simp [mul_add]
      map_smul' := fun a b => by
        apply RingOfIntegers.ext
        show (g : K)⁻¹ * H.B (a • (b : V)) l' = algebraMap (𝓞 K) K a * ((g : K)⁻¹ * H.B b l')
        rw [← algebraMap_smul K a, map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring }
  obtain ⟨m, hm, hφ⟩ := GlobalTheory.UnimodQuot.exists_lattice_rep H hU S φ
  have hw : ∀ a : Fin (r + 1), H.B (F.e a) (l' + (g : K) • (-m)) = 0 := by
    intro a
    have haS : F.e a ∈ S := by
      refine Fin.lastCases ?_ (fun b => ?_) a
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left (e_mem_Xa F b b.2)
    obtain ⟨s, hs⟩ := GlobalTheory.UnimodQuot.exists_smul_mem ((isLatMod_top_bot_iff Λ).1 hU.1) (F.e a)
    have hs0 : algebraMap (𝓞 K) K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
    have hs' : algebraMap (𝓞 K) K s • F.e a ∈ Λ := by rw [algebraMap_smul]; exact hs
    have e : H.B (algebraMap (𝓞 K) K s • F.e a) m = (g : K)⁻¹ * H.B (algebraMap (𝓞 K) K s • F.e a) l' :=
      hφ ⟨_, hs', S.smul_mem _ haS⟩
    rw [eq_inv_mul_iff_mul_eq₀ hg0] at e
    apply mul_left_cancel₀ hs0
    simp only [map_add, map_neg, map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, map_natCast,
      smul_eq_mul] at e ⊢
    linear_combination -e
  obtain ⟨x, hx, hxw⟩ := hlift _ hw
  have hneg : l' + (g : K) • (-m) - x - (l' + (g : K) • (-m)) ∈ F.X := by
    have := F.X.neg_mem hx
    convert this using 1; abel
  refine ⟨l' + (g : K) • (-m) - x, (mem_iota F F' Λ g _ _).2 ⟨hy', ?_, l', hl', -m, Λ.neg_mem hm, hx', hneg⟩⟩
  exact (mem_perp_lattice_flag_iff F F' Λ _).2 ⟨fun v hv => orth_symm (hxw v hv), _,
    Λ.add_mem hl' (gsmul_mem g (Λ.neg_mem hm)), hneg⟩
end GlobalTheory.ModIdent
