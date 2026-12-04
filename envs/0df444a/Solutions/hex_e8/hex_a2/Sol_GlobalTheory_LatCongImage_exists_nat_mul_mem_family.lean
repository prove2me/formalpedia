-- Prove2me | solution 1 for GlobalTheory.LatCongImage.exists_nat_mul_mem_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:26:25.427608+00:00
-- url     : https://prove2.me/submissions/0ad4e3b0-0566-4da8-96ba-00f9c8a539e8

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_19.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeAdelicMatrixIntegralTranslate
import Definitions.hex_6a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatSmulMemLattice
import Definitions.hex_50.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalCongruenceLevelContained
import Theorems.hex_95.hex_76.Thm_GlobalTheory_LatCongImage_exists_nat_mul_mem
import Theorems.hex_4d.hex_91.Thm_GlobalTheory_AdelicMatLat_exists_nat_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.LatCongImage
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LatCongImage
theorem _root_.solution (F : Subfield E) {ι : Type} [Fintype ι] (x : ι → FiniteAdeleRing (𝓞 F) F ⊗[F] E) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, (d : FiniteAdeleRing (𝓞 F) F ⊗[F] E) * x i ∈ intT F := by
  classical
  choose d hd h using fun i => exists_nat_mul_mem F (x i)
  refine ⟨∏ i, d i, Finset.prod_pos fun i _ => hd i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Nat.cast_mul, mul_assoc]
  exact mul_mem (natCast_mem _ _) (h i)
end GlobalTheory.LatCongImage
