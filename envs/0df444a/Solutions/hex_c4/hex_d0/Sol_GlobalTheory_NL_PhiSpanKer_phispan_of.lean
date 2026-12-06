-- Prove2me | solution 1 for GlobalTheory.NL.PhiSpanKer.phispan_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:04:01.544756+00:00
-- url     : https://prove2.me/submissions/9df4e57a-e825-4771-89ea-fa77b9dda0c1

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_cd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAndDecompletion
import Definitions.hex_f5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLetterRingFrobeniusDecompositionStatement
import Definitions.hex_96.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFrobeniusFlatCrystallineStatement
import Definitions.hex_e4.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachKernelMemFrobeniusSpanAfterQPow
import Theorems.hex_db.hex_a5.Thm_GlobalTheory_NL_PhiSpanKer_map_smulA
import Theorems.hex_68.hex_79.Thm_GlobalTheory_NL_PhiSpanKer_mem_sum_form
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.PhiSpanKer
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {m : ℕ} (u : Fin m → LetA O n)
theorem solution (hdec : ∀ a : LetA O n, ∃ c : Fin m → LetA O n, a = ∑ j, u j * W.φA (c j))
    {T₀ T₁ T₂ : LocLat G Qp LL O} (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L)
    (hinj : Function.Injective (W.map ι)) (hex : Function.Exact (W.map ι) (W.map π))
    (hπN : ∀ x ∈ W.N T₁, W.map π x ∈ W.N T₂)
    (hind : ∀ z : Fin m → W.DD T₂, (∀ j, z j ∈ W.N T₂) →
      ∑ j, u j • W.φD T₂ (z j) = 0 → ∀ j, z j = 0) :
    ∀ y ∈ (W.N T₁).comap ((W.map ι).restrictScalars (LetA O n)),
      ∃ k : ℕ, W.Q ^ k • y ∈ φspan W T₀ ((W.N T₁).comap ((W.map ι).restrictScalars (LetA O n))) := by
  intro y hy
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply] at hy
  obtain ⟨k, hk⟩ := W.N_φinv T₁ _ hy
  refine ⟨k, ?_⟩
  have hk' : W.Q ^ k • W.map ι y ∈ φspan W T₁ (W.N T₁) := hk
  obtain ⟨w, hw, he⟩ := mem_sum_form W u T₁ (W.N T₁) hdec hk'
  have hπ0 : ∀ j, W.map π (w j) = 0 := by
    refine hind _ (fun j => hπN _ (hw j)) ?_
    have h1 := congrArg (W.map π) he
    rw [map_smulA, (hex _).2 ⟨y, rfl⟩, smul_zero, map_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smulA, W.map_φ]
  choose w' hw' using fun j => (hex (w j)).1 (hπ0 j)
  have hmem : ∀ j, w' j ∈ (W.N T₁).comap ((W.map ι).restrictScalars (LetA O n)) := by
    intro j
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, hw']
    exact hw j
  have heq : W.Q ^ k • y = ∑ j, u j • W.φD T₀ (w' j) := by
    apply hinj
    rw [map_smulA, he, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smulA, W.map_φ, hw']
  rw [heq]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w' j, hmem j, rfl⟩)
