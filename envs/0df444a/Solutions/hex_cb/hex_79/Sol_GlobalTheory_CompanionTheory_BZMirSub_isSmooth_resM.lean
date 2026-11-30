-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZMirSub.isSmooth_resM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:24:39.207145+00:00
-- url     : https://prove2.me/submissions/d6b45f54-79cd-4b17-912c-bd63b97623ce

import Mathlib
import Definitions.hex_be.hex_1c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspLinesIrr
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_98.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPhiMinusExact
import Definitions.hex_66.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPsiMinusExact
import Definitions.hex_3c.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinus
import Definitions.hex_70.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinus
import Definitions.hex_fe.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativePreservesSubquotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir Zc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirSub
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZMirSub
theorem _root_.solution {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin (n + 1)) k) V) (h : IsSmooth π) : IsSmooth (resM k π).ρ := fun v =>
  (h v).preimage continuous_subtype_val
end GlobalTheory.CompanionTheory.BZMirSub
