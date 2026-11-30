-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.GenTr.eS_eS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:38:41.822568+00:00
-- url     : https://prove2.me/submissions/6c524447-b442-4aab-8516-e0d3504ef2df

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrETransposeEqPhiSeq
import Definitions.hex_8c.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValueNegationStatement
import Definitions.hex_9d.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorCenterExpansion
import Theorems.hex_c6.hex_f2.Thm_GlobalTheory_CompanionTheory_WaveMult_GenTr_eS_apply
import Theorems.hex_ed.hex_01.Thm_GlobalTheory_CompanionTheory_WaveMult_Eu_agree_GLs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.GenTr
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveMult.GenTr
theorem _root_.solution (hR : RCalc) (s : Bool) (a b c d : Fin n) (f : Sm n V) {g : Mat n} (hg : g ∈ GLs n) :
    (eS hR s a b (eS hR s c d f)).1 g = Eu s a b (Eu s c d f.1) g := by
  rw [eS_apply hR s a b _ hg]
  exact Eu_agree_GLs s a b (fun x hx => eS_apply hR s c d f hx) g hg
end GlobalTheory.CompanionTheory.WaveMult.GenTr
