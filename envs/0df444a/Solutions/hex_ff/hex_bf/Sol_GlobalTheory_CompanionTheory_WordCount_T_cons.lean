-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WordCount.T_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:45:48.270082+00:00
-- url     : https://prove2.me/submissions/fb99cfc8-f280-4a93-8f04-760398f07c70

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_95.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalShuffleCountProduct
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordCount
variable {α : Type*}
namespace GlobalTheory.CompanionTheory.WordCount
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] (a : α) (L : List α) (E : ι → List α) :
    T (a :: L) E = ∑ i, if (E i).head? = some a then T L (Function.update E i (E i).tail) else 0 := by
  rfl
end GlobalTheory.CompanionTheory.WordCount
