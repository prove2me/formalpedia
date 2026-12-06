-- Prove2me | solution 1 for GlobalTheory.T.wachSaturation_Q_power_mem_frobenius_span
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:33:57.392606+00:00
-- url     : https://prove2.me/submissions/d95de073-1c74-49a1-a841-493fb2018442

import Mathlib
import Definitions.hex_aa.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationQPowerMemFrobeniusSpan
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_78.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSatMOfSmul
import Definitions.hex_2f.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationQPowerMemFrobeniusSpanStatement
import Theorems.hex_38.hex_7b.Thm_GlobalTheory_NL_Coker_le_satM
import Theorems.hex_0f.hex_80.Thm_GlobalTheory_NL_Coker_satM_le
import Theorems.hex_e1.hex_3c.Thm_GlobalTheory_NL_SatPhiSpan_Qpow_mem_of_mem_image
import Theorems.hex_b7.hex_b9.Thm_GlobalTheory_NL_SatPhiSpan_basisDD_apply
import Theorems.hex_17.hex_42.Thm_GlobalTheory_NL_SatPhiSpan_mem_span_of_smul_mem
import Theorems.hex_9f.hex_f1.Thm_GlobalTheory_NL_SatPhiSpan_natCast_pow_mul_eq_zero
import Theorems.hex_23.hex_82.Thm_GlobalTheory_NL_SatPhiSpan_phi_injective
import Theorems.hex_20.hex_ae.Thm_GlobalTheory_NL_SatPhiSpan_span_phi_eq_top
import Theorems.hex_41.hex_26.Thm_P2M_GlobalTheory_NL_SatPhiSpan__D_smulA_538aa98fe2a8
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.NL.SatPhiSpan
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.Coker
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W}
theorem Qpow_mem_φspan_satM {T₁ T₂ : LocLat G Qp LL O} (l : ℕ) (hpl : PD.p = l)
    (htf : ∀ (k : ℕ) (a : LetA O n), ((PD.p : ℕ) : LetA O n) ^ k * a = 0 → a = 0)
    (π : LatHom T₁.L T₂.L) (hc₁ : IsCrys PD T₁.ρ) (hc₂ : IsCrys PD T₂.ρ)
    (hfree : FreeA W T₂ (satM l ((W.N T₁).map (mapA W π)) (W.N T₂)))
    (hbc : IsBaseChange W.EE (satM l ((W.N T₁).map (mapA W π)) (W.N T₂)).subtype) :
    ∀ y ∈ satM l ((W.N T₁).map (mapA W π)) (W.N T₂), ∃ k : ℕ,
      W.Q ^ k • y ∈ φspan W T₂ (satM l ((W.N T₁).map (mapA W π)) (W.N T₂)) := by
  subst hpl
  have hN2 : (W.N T₁).map (mapA W π) ≤ W.N T₂ := by
    rintro _ ⟨x, hx, rfl⟩
    exact W.map_N π hc₁ hc₂ x hx
  have hS : (W.N T₁).map (mapA W π) ≤ satM PD.p ((W.N T₁).map (mapA W π)) (W.N T₂) :=
    le_satM PD.p hN2
  obtain ⟨r, b, hbS, hu⟩ := hfree
  have hβb : ∀ j, basisDD hbS hu hbc j = b j := basisDD_apply hbS hu hbc
  have hβ : ∀ j, ∃ m : ℕ, W.Q ^ m • basisDD hbS hu hbc j ∈
      Submodule.span (LetA O n) (Set.range (W.φD T₂)) := by
    intro j
    obtain ⟨m, hm⟩ := W.N_φinv T₂ (basisDD hbS hu hbc j)
      (by rw [hβb]; exact satM_le _ _ _ (hbS j))
    exact ⟨m, Submodule.span_mono (Set.image_subset_range _ _) hm⟩
  have htop := span_phi_eq_top (basisDD hbS hu hbc) hβ
  have hinj := phi_injective (basisDD hbS hu hbc) htop
  set c : Fin r → W.DD T₂ := fun j => W.φD T₂ (basisDD hbS hu hbc j) with hc
  have hsurj : ∀ z : W.DD T₂, ∃ e : Fin r → W.EE, ∑ j, e j • c j = z := fun z =>
    (Submodule.mem_span_range_iff_exists_fun W.EE).1 (htop ▸ Submodule.mem_top)
  have hcb : ∀ j, c j = W.φD T₂ (b j) := fun j => by simp only [hc, hβb]
  have hRc : φspan W T₂ (satM PD.p ((W.N T₁).map (mapA W π)) (W.N T₂)) =
      Submodule.span (LetA O n) (Set.range c) := by
    apply le_antisymm
    · rw [φspan, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, ha, -⟩ := hu x hx
      rw [ha, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [φD_smulA]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hcb j⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [hcb]
      exact Submodule.subset_span ⟨b j, hbS j, rfl⟩
  intro y hy
  obtain ⟨-, k, hk1, hk2⟩ := hy
  obtain ⟨j₁, hj₁⟩ := Qpow_mem_of_mem_image π hS hk1
  obtain ⟨j₂, hj₂⟩ := Qpow_mem_of_mem_image π hS hk2
  refine ⟨j₁ + j₂, ?_⟩
  rw [hRc] at hj₁ hj₂ ⊢
  apply mem_span_of_smul_mem htf c hsurj hinj _ k
  · have e : ((PD.p : ℕ) : LetA O n) ^ k • W.Q ^ (j₁ + j₂) • y =
        W.Q ^ j₂ • W.Q ^ j₁ • ((PD.p : ℕ) : LetA O n) ^ k • y := by
      simp only [smul_smul]; congr 1; ring
    rw [e]
    exact Submodule.smul_mem _ _ hj₁
  · have e : (letπ : LetA O n) ^ k • W.Q ^ (j₁ + j₂) • y =
        W.Q ^ j₁ • W.Q ^ j₂ • (letπ : LetA O n) ^ k • y := by
      simp only [smul_smul]; congr 1; ring
    rw [e]
    exact Submodule.smul_mem _ _ hj₂
end Generic
end GlobalTheory.NL.SatPhiSpan
end
end
section
noncomputable section
namespace GlobalTheory.NL.SatPhiSpan
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.Coker
theorem satM_Qpow_mem_φspan : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ (T₁ T₂ : Lt K LL) (π : LatHom T₁.L T₂.L), IsCrys ((D.loc l).PD K) T₁.ρ → IsCrys ((D.loc l).PD K) T₂.ρ → FreeA W T₂ (GlobalTheory.NL.Coker.satM l ((W.N T₁).map (mapA W π)) (W.N T₂)) → IsBaseChange W.EE (GlobalTheory.NL.Coker.satM l ((W.N T₁).map (mapA W π)) (W.N T₂)).subtype → ∀ y ∈ GlobalTheory.NL.Coker.satM l ((W.N T₁).map (mapA W π)) (W.N T₂), ∃ k : ℕ, W.Q ^ k • y ∈ φspan W T₂ (GlobalTheory.NL.Coker.satM l ((W.N T₁).map (mapA W π)) (W.N T₂)) := by
  intro D HW F l _ K s LL h W T₁ T₂ π hc₁ hc₂ hfree hbc
  have hp : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  refine Qpow_mem_φspan_satM (W := W) l hp ?_ π hc₁ hc₂ hfree hbc
  intro k a ha
  rw [hp] at ha
  exact natCast_pow_mul_eq_zero k a ha
end GlobalTheory.NL.SatPhiSpan
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ (T₁ T₂ : Lt K LL) (π : LatHom T₁.L T₂.L), IsCrys ((D.loc l).PD K) T₁.ρ → IsCrys ((D.loc l).PD K) T₂.ρ → FreeA W T₂ (GlobalTheory.NL.Coker.satM l ((W.N T₁).map (mapA W π)) (W.N T₂)) → IsBaseChange W.EE (GlobalTheory.NL.Coker.satM l ((W.N T₁).map (mapA W π)) (W.N T₂)).subtype → ∀ y ∈ GlobalTheory.NL.Coker.satM l ((W.N T₁).map (mapA W π)) (W.N T₂), ∃ k : ℕ, W.Q ^ k • y ∈ φspan W T₂ (GlobalTheory.NL.Coker.satM l ((W.N T₁).map (mapA W π)) (W.N T₂)) := by
  first | exact @GlobalTheory.NL.SatPhiSpan.satM_Qpow_mem_φspan | exact GlobalTheory.NL.SatPhiSpan.satM_Qpow_mem_φspan | (intros; apply GlobalTheory.NL.SatPhiSpan.satM_Qpow_mem_φspan <;> assumption)
