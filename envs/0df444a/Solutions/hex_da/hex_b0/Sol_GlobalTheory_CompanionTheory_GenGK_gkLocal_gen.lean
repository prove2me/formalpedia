-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GenGK.gkLocal_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:02:04.097978+00:00
-- url     : https://prove2.me/submissions/96620b63-965a-464d-ba28-cc53d9999781

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_de.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissible
import Definitions.hex_9a.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandKazhdanLocal
import Theorems.hex_07.hex_60.Thm_GlobalTheory_CompanionTheory_GKLocalProof_gkLocal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenGK
namespace GlobalTheory.CompanionTheory.GenGK
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    GlobalTheory.Published.IrreducibleAdmissibleGL → Zc.Cos.GKLocal k :=
  fun hA => GlobalTheory.CompanionTheory.GKLocalProof.gkLocal hA
end GlobalTheory.CompanionTheory.GenGK
