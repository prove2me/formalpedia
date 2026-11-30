-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EigTorus.eigU_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:57:40.174174+00:00
-- url     : https://prove2.me/submissions/af74be04-0173-486f-bae1-34f3b38623a7

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_87.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwGLOfDiag
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_0c.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetLemmaHoldsStatement
import Definitions.hex_f6.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatumStatement
import Definitions.hex_97.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantUnipotentContractionStatement
import Definitions.hex_93.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryJacquetEigenvectorExists
import Theorems.hex_88.hex_f5.Thm_GlobalTheory_CompanionTheory_EigTorus_eigU_of
import Theorems.hex_16.hex_19.Thm_GlobalTheory_CompanionTheory_KUFactsU_kuFacts
import Theorems.hex_d3.hex_2e.Thm_GlobalTheory_T_dominant_unipotent_contraction
import Theorems.hex_11.hex_27.Thm_GlobalTheory_T_iwahori_unipotent_datum
import Theorems.hex_86.hex_01.Thm_GlobalTheory_T_jacquet_lemma_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EigTorus
namespace GlobalTheory.CompanionTheory.EigTorus
theorem _root_.solution :
    ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q n : ℕ)
    (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GU σ n) V),
    IsUnramInv ϖ σ q → IsAdmissible ρ → ∀ y : V, y ∉ jacU ρ →
    (∀ k ∈ KU σ n, IsDiagM (k : GL (Fin n) L) → ρ k y - y ∈ jacU ρ) →
    ∃ (y' : V) (ξ : GU σ n → ℂ), y' ∉ jacU ρ ∧ (∀ t : GU σ n, IsDiagM (t : GL (Fin n) L) → ρ t y' - ξ t • y' ∈ jacU ρ) ∧
      ∀ k ∈ KU σ n, IsDiagM (k : GL (Fin n) L) → ξ k = 1 :=
  eigU_of GlobalTheory.T.iwahori_unipotent_datum GlobalTheory.T.dominant_unipotent_contraction GlobalTheory.CompanionTheory.KUFactsU.kuFacts (fun G _ _ _ => GlobalTheory.T.jacquet_lemma_holds G)
end GlobalTheory.CompanionTheory.EigTorus
