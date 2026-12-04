-- Prove2me | solution 1 for GlobalTheory.CompScale.exists_nat_mul_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:18:34.975573+00:00
-- url     : https://prove2.me/submissions/9b1859c8-e115-4421-b9bc-bb1a9da606ff

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_db.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrbitLatticesInfFrameSpanEq
import Definitions.hex_c3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotallyPositiveOrthogonalOfTwoFlagExtendedSpacesStatement
import Definitions.hex_7a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalDecompositionLocalNondegenerateStatement
import Definitions.hex_c7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompletionLatticeInfOrthEqOrthPartStatement
import Definitions.hex_2b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNatSmulMemOfMemSpan
import Definitions.hex_9f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasedFlagPairLatticeContainment
import Theorems.hex_f6.hex_b5.Thm_GlobalTheory_CompScale_exists_nat_mul
import Theorems.hex_4a.hex_00.Thm_GlobalTheory_CompScale_range_mul
import Theorems.hex_0f.hex_89.Thm_GlobalTheory_CompScale_natCast_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompScale
variable {D : D7}
namespace GlobalTheory.CompScale
theorem _root_.solution {ι : Type} [Fintype ι] (f : ι → D.host.E) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, (n : D.host.E) * f i ∈ Set.range (algebraMap (𝓞 D.host.E) D.host.E) := by
  choose m hm0 hm using fun i => exists_nat_mul (D := D) (f i)
  refine ⟨∏ i, m i, Finset.prod_pos fun i _ => hm0 i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ m (Finset.mem_univ i), Nat.cast_mul, mul_comm ((m i : ℕ) : D.host.E), mul_assoc]
  exact range_mul (natCast_mem _) (hm i)
end GlobalTheory.CompScale
