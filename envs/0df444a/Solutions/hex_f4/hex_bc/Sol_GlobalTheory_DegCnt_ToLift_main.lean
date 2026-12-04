-- Prove2me | solution 1 for GlobalTheory.DegCnt.ToLift.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:42:45.488156+00:00
-- url     : https://prove2.me/submissions/9a9f31f9-90ed-4075-be1f-5ae4b8d1ecc3

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_3e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefinitePartLatticeDiscriminantEqQuotienStatement
import Definitions.hex_86.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIotaStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLiftEmbeddedDatumOfTerm
import Theorems.hex_29.hex_fe.Thm_GlobalTheory_DegCnt_ToLift_exists_proj
import Theorems.hex_b5.hex_8c.Thm_GlobalTheory_DegCnt_ToLift_genBy_latIn
import Theorems.hex_28.hex_a4.Thm_GlobalTheory_DegCnt_ToLift_isModIso_latIn
import Theorems.hex_1d.hex_2e.Thm_GlobalTheory_DegCnt_ToLift_dual_latIn
import Theorems.hex_72.hex_3c.Thm_GlobalTheory_DegCnt_ToLift_intLat_latIn
import Theorems.hex_5e.hex_d2.Thm_GlobalTheory_DegCnt_ToLift_exists_res
import Theorems.hex_0c.hex_ec.Thm_GlobalTheory_DegCnt_ToLift_fixLat_comap
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b3.hex_4f.Thm_GlobalTheory_DegCnt_DelScale_idx_latIn
import Theorems.hex_1e.hex_15.Thm_GlobalTheory_DegCnt_DelScale_le_of_latMod
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_HermLat_mem_dual_iff
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
import Theorems.hex_74.hex_be.Thm_GlobalTheory_T_flagPairDefinitePartLattice_discriminant_eq_quotient
import Theorems.hex_8c.hex_27.Thm_GlobalTheory_T_flagPairDefiniteThetaLattice_le_fixed_index_bound
import Theorems.hex_04.hex_d7.Thm_GlobalTheory_T_hermFramePairNormalForm_geometry_summary
import Theorems.hex_58.hex_66.Thm_GlobalTheory_T_isHermIsometryGraphModScalar_flagPairIota
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks


section
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.DegCnt.ToLift
open GlobalTheory.Mass GlobalTheory.DegCnt.DelScale
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {S I C : Submodule K V}
private theorem flag_X_isotropic {H : HermSpace K V} {r : ℕ} (F : FlagD H r) :
    ∀ x ∈ F.X, ∀ y ∈ F.X, H.B x y = 0 := by
  have hgen : ∀ a : Fin r, F.X ≤ LinearMap.ker (H.B (F.e a.castSucc)) := by
    intro a
    unfold FlagD.X FlagD.Xa
    rw [Submodule.span_le]
    rintro _ ⟨b, -, rfl⟩
    simpa using F.iso a b
  intro x hx y hy
  have hXy : F.X ≤ LinearMap.ker (H.B.flip y) := by
    unfold FlagD.X FlagD.Xa
    rw [Submodule.span_le]
    rintro _ ⟨a, -, rfl⟩
    simpa using hgen a hy
  simpa using hXy hx
private theorem apply_mem_one_of_mem_flagPairDefinitePartLattice {H : HermSpace K V} {r : ℕ} (F F' : FlagD H r) {Λ : Submodule (𝓞 K) V}
    (hΛ : ∀ x ∈ Λ, ∀ y ∈ Λ, H.B x y ∈ (1 : Submodule (𝓞 K) K)) :
    ∀ x ∈ flagPairDefinitePartLattice F F' Λ, ∀ y ∈ flagPairDefinitePartLattice F F' Λ, H.B x y ∈ (1 : Submodule (𝓞 K) K) := by
  intro x hx y hy
  have hx1 := Submodule.mem_inf.1 (Submodule.mem_inf.1 hx).1
  have hy1 := Submodule.mem_inf.1 (Submodule.mem_inf.1 hy).1
  have hxp : ∀ w ∈ F.X ⊔ F'.X, H.B x w = 0 := (GlobalTheory.HermLat.mem_perp_iff H (F.X ⊔ F'.X) x).1 hx1.1
  have hyp : ∀ w ∈ F.X ⊔ F'.X, H.B y w = 0 := (GlobalTheory.HermLat.mem_perp_iff H (F.X ⊔ F'.X) y).1 hy1.1
  obtain ⟨l, hl, u, hu, rfl⟩ := Submodule.mem_sup.1 hx1.2
  obtain ⟨m, hm, v, hv, rfl⟩ := Submodule.mem_sup.1 hy1.2
  have huX : u ∈ F.X ⊔ F'.X := Submodule.mem_sup_left hu
  have hvX : v ∈ F.X ⊔ F'.X := Submodule.mem_sup_left hv
  have a1 : H.B (l + u) v = 0 := hxp v hvX
  have a2 : H.B u (m + v) = 0 := by rw [← H.herm, hyp u huX, star_zero]
  have a3 : H.B u v = 0 := flag_X_isotropic F u hu v hv
  have a4 : H.B u m = 0 := by
    have h' := a2
    rw [map_add (H.B u) m v, a3, add_zero] at h'
    exact h'
  rw [map_add (H.B (l + u)) m v, a1, add_zero, map_add H.B l u, LinearMap.add_apply, a4, add_zero]
  exact hΛ l hl m hm
end GlobalTheory.DegCnt.ToLift
end

set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.ToLift
open GlobalTheory.Mass GlobalTheory.DegCnt.DelScale
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {S I C : Submodule K V}
namespace GlobalTheory.DegCnt.ToLift
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ) (N : NF H r), ∀ (g : ℕ) (Λ : Submodule (𝓞 K) V), 1 ≤ g → N.IsTerm g Λ → ∃ H' : HermSpace K N.Wt, (∀ x y, H'.B x y = H.B x y) ∧ GlobalTheory.Mass.PD H'.B.flip ∧ GlobalTheory.Mass.IsIntLat H'.B.flip (GlobalTheory.Mass.latIn N.Wt (flagPairDefinitePartLattice N.F N.F' Λ)) ∧ (GlobalTheory.Mass.discN H'.B.flip (GlobalTheory.Mass.latIn N.Wt (flagPairDefinitePartLattice N.F N.F' Λ)) : ℝ) = N.NT ^ 2 ∧ GenBy (Formalism.HermitianLatticesTheory.dual H'.B.flip (GlobalTheory.Mass.latIn N.Wt (flagPairDefinitePartLattice N.F N.F' Λ))) (GlobalTheory.Mass.latIn N.Wt (flagPairDefinitePartLattice N.F N.F' Λ)) 1 ∧ IsDat H' g (GlobalTheory.Mass.latIn N.Wt (flagPairDefinitePartLattice N.F N.F' Λ)) N.j (N.gI g Λ) (GlobalTheory.Mass.latIn N.Wt (flagPairDefinitePartLattice N.F' N.F Λ), (iotaGraph N.F N.F' Λ (g : 𝓞 K)).comap ((N.Wt.subtype.prodMap N.Wt.subtype).restrictScalars (𝓞 K))) := by
  intro K V _ _ _ _ _ _ _ _ H hK r N g Λ hg hT
  obtain ⟨-, hLift, -, -, -, -, hwS, -, hPD, -, -, -⟩ := GlobalTheory.T.hermFramePairNormalForm_geometry_summary K V H hK r N
  obtain ⟨hdel, hdel', hgen, hM, hM', -⟩ := GlobalTheory.T.flagPairDefinitePartLattice_discriminant_eq_quotient K V H hK r N g Λ hg hT
  have hiso := GlobalTheory.T.isHermIsometryGraphModScalar_flagPairIota K V H hK r N g Λ hg hT
  obtain ⟨hThLa, -, -, -, -, hgenLa, -, hTh⟩ := GlobalTheory.T.flagPairDefiniteThetaLattice_le_fixed_index_bound K V H hK r N g Λ hg hT
  obtain ⟨H', hH, hPD'⟩ := exists_res H hPD
  have hd : N.Wt ⊓ II N.F N.F' = ⊥ := hLift.2.1
  have ho : ∀ y ∈ wSp N.F N.F', ∀ i ∈ II N.F N.F', H.B y i = 0 := fun y hy i hi =>
    (GlobalTheory.HermLat.mem_perp_iff H (V0 N.F N.F') y).1 hy i
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_inf.1 hi).1))
  have hΛ : ∀ x ∈ Λ, ∀ y ∈ Λ, H.B x y ∈ (1 : Submodule (𝓞 K) K) := by
    intro x hx y hy
    have hdu : dual H Λ = Λ := hT.1.1.2
    rw [← hdu] at hx
    exact ((GlobalTheory.HermLat.mem_dual_iff H _ x).1 hx).2 y (hdu.symm ▸ hy)
  obtain ⟨p, hpC, hpI, -, -⟩ := exists_proj hwS hd
  obtain ⟨hIM, hMS⟩ := le_of_latMod hM
  obtain ⟨hIM', hMS'⟩ := le_of_latMod hM'
  obtain ⟨hInt, hdisc⟩ := intLat_latIn hwS hd H H' hH ho hM (apply_mem_one_of_mem_flagPairDefinitePartLattice N.F N.F' hΛ)
  obtain ⟨hInt', hdisc'⟩ := intLat_latIn hwS hd H H' hH ho hM' (apply_mem_one_of_mem_flagPairDefinitePartLattice N.F' N.F hΛ)
  obtain ⟨-, hDS, hDeq⟩ := dual_latIn hwS H H' hH ho hM
  have hILa : rs (𝓞 K) (II N.F N.F') ≤ latLa N.F N.F' Λ (g : 𝓞 K) := (le_of_latMod hTh).1.trans hThLa
  have hfix := fixLat_comap (C := N.Wt) (iotaGraph N.F N.F' Λ (g : 𝓞 K))
  refine ⟨H', hH, hPD', hInt, ?_, ?_, ?_⟩
  · rw [hdisc, hdel]
  · rw [← hDeq]
    exact genBy_latIn hwS hd hIM hDS hgen
  · unfold IsDat
    dsimp only
    refine ⟨hInt', ?_, isModIso_latIn hwS H H' hH hg hIM' hMS' hIM hMS hiso, ?_, ?_⟩
    · have hr : (GlobalTheory.Mass.discN H'.B.flip (GlobalTheory.Mass.latIn N.Wt (flagPairDefinitePartLattice N.F' N.F Λ)) : ℝ) =
          GlobalTheory.Mass.discN H'.B.flip (GlobalTheory.Mass.latIn N.Wt (flagPairDefinitePartLattice N.F N.F' Λ)) := by
        rw [hdisc', hdisc, hdel, hdel']
      exact_mod_cast hr
    · rw [hfix]
      change GlobalTheory.HermLat.idx (latIn N.Wt (flagPairDefinitePartLattice N.F N.F' Λ)) (latIn N.Wt (latLa N.F N.F' Λ (g : 𝓞 K))) = _
      rw [idx_latIn p hpC hpI hIM hMS hILa]
      rfl
    · rw [hfix]
      exact genBy_latIn hwS hd hILa hMS hgenLa
end GlobalTheory.DegCnt.ToLift
