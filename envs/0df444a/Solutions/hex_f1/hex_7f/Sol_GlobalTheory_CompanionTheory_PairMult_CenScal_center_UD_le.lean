-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.CenScal.center_UD_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:13:00.974995+00:00
-- url     : https://prove2.me/submissions/636a32a4-eba1-4d7f-a5aa-e1dbcc70c4cf

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterEnvelopingAlgebraDirectSum
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_2a.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermParabolicFiniteType
import Definitions.hex_18.hex_66.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSumStatement
import Definitions.hex_78.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegRightMulLetterShiftApply
import Theorems.hex_09.hex_24.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_center_gl_le
import Theorems.hex_34.hex_80.Thm_P2M_GlobalTheory_CompanionTheory_PairMult_CenScal_mi___055e2b19ef45
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_22.hex_1e.Thm_GlobalTheory_EnvCentre_center_directSum
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.PairMult
noncomputable section
open Finset
open Formalism.REAL (GlRel qdet qminor Tm)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.CenScal
variable {n : ℕ}
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open UniversalEnvelopingAlgebra
variable {M : ℕ} (d : Fin M → ℕ)
namespace GlobalTheory.CompanionTheory.PairMult.CenScal
theorem _root_.solution : Subalgebra.center ℂ (UD d) ≤
    Algebra.adjoin ℂ (⋃ i, Set.range fun u : ℂ => mi d i (qdet (eu (d i)) u)) := by
  rw [GlobalTheory.EnvCentre.center_directSum (Fin M) (fun i => Gl (d i)) (mi d) (mi_ι d), Algebra.adjoin_le_iff]
  intro z hz
  obtain ⟨i, c, hc, rfl⟩ := Set.mem_iUnion.1 hz
  have hle : Algebra.adjoin ℂ (Set.range (qdet (eu (d i)))) ≤
      (Algebra.adjoin ℂ (⋃ i, Set.range fun u : ℂ => mi d i (qdet (eu (d i)) u))).comap (mi d i) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨u, rfl⟩
    exact Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨i, u, rfl⟩)
  exact hle (center_gl_le _ hc)
end GlobalTheory.CompanionTheory.PairMult.CenScal
