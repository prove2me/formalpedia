-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeJacquet.mem_unipRad_of_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:45:53.477212+00:00
-- url     : https://prove2.me/submissions/4a0ef1ca-663a-447b-bd93-d4d5e485140c

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_da.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriBlockUpperLeviLower
import Definitions.hex_02.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenIsCompactPrincipal
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeFunctionConstantTermVanishSplitPlace
import Definitions.hex_cf.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorJacquetEigenRight
import Theorems.hex_3d.hex_f0.Thm_GlobalTheory_TypeConstLoc_mem_unipRad_stdBlocks_iff
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeJacquet
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.HeckeJacquet
theorem _root_.solution {N : ℕ} (d : Fin 2 → ℕ) (hd : ∑ a, d a = N) {g : GL (Fin N) k}
    (h : ∀ i j : Fin N, (g : Matrix (Fin N) (Fin N) k) i j ≠ (1 : Matrix (Fin N) (Fin N) k) i j →
      (i : ℕ) < d 0 ∧ d 0 ≤ (j : ℕ)) :
    g ∈ unipRad k (stdBlocks d hd) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, d = ![a, b] := ⟨d 0, d 1, by ext i; fin_cases i <;> rfl⟩
  exact (GlobalTheory.TypeConstLoc.mem_unipRad_stdBlocks_iff hd).2 h
end GlobalTheory.CompanionTheory.HeckeJacquet
