-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Lbc.c3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:39:55.147803+00:00
-- url     : https://prove2.me/submissions/4fcaa274-3f4f-4899-ac39-6f1892a10e8a

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_94.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetFixedVectorLiftStatement
import Definitions.hex_9b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetProjectionFixedSurjectiveStatement
import Definitions.hex_89.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictlyDominantHeckeKernelStatement
import Definitions.hex_63.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsBisTer
import Theorems.hex_d5.hex_3e.Thm_GlobalTheory_T_jacquet_fixed_vector_lift
import Theorems.hex_d9.hex_da.Thm_GlobalTheory_T_jacquet_projection_fixed_surjective
import Theorems.hex_ff.hex_48.Thm_GlobalTheory_T_strictly_dominant_hecke_kernel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Lbc
namespace GlobalTheory.CompanionTheory.Lbc
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], PositivityTheory.Lbc.C3 k := by
  intro k _ _ _ _ N h d hd J hJo hJc hJf hpos V _ _ π hπ
  exact ⟨GlobalTheory.T.jacquet_projection_fixed_surjective k N h d hd J hJo hJc hJf hpos V π hπ.1,
    GlobalTheory.T.jacquet_fixed_vector_lift k N h d hd J hJo hJc hJf hpos V π hπ,
    GlobalTheory.T.strictly_dominant_hecke_kernel k N h d hd J hJo hJc hJf hpos V π hπ.1⟩
end GlobalTheory.CompanionTheory.Lbc
