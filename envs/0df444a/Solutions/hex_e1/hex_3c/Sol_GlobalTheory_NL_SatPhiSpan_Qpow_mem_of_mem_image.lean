-- Prove2me | solution 1 for GlobalTheory.NL.SatPhiSpan.Qpow_mem_of_mem_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:38:45.768793+00:00
-- url     : https://prove2.me/submissions/c7f1fa97-53ee-4983-8c9c-548f02ec84fd

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_78.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSatMOfSmul
import Definitions.hex_aa.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationQPowerMemFrobeniusSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.SatPhiSpan
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.Coker
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W}
namespace GlobalTheory.NL.SatPhiSpan
theorem _root_.solution {T₁ T₂ : LocLat G Qp LL O} (π : LatHom T₁.L T₂.L)
    {S : Submodule (LetA O n) (W.DD T₂)} (hS : (W.N T₁).map (mapA W π) ≤ S)
    {w : W.DD T₂} (hw : w ∈ (W.N T₁).map (mapA W π)) : ∃ j : ℕ, W.Q ^ j • w ∈ φspan W T₂ S := by
  obtain ⟨x, hx, rfl⟩ := hw
  obtain ⟨j, hj⟩ := W.N_φinv T₁ x hx
  refine ⟨j, ?_⟩
  have hle : (Submodule.span (LetA O n) (W.φD T₁ '' (W.N T₁ : Set (W.DD T₁)))).map (mapA W π) ≤
      φspan W T₂ S := by
    rw [Submodule.map_span_le]
    rintro _ ⟨z, hz, rfl⟩
    apply Submodule.subset_span
    exact ⟨mapA W π z, hS ⟨z, hz, rfl⟩, (W.map_φ π z).symm⟩
  have := hle ⟨_, hj, rfl⟩
  rw [map_smul] at this
  exact this
end GlobalTheory.NL.SatPhiSpan
