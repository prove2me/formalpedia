-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CutOff.glue_cInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:36:18.786763+00:00
-- url     : https://prove2.me/submissions/df140474-2e77-4596-b9b2-855692bb93fc

import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
import Definitions.hex_2f.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteAdelicLatticeOpenCompactStatement
import Definitions.hex_a2.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorAdelicLatticeCompactStatement
import Definitions.hex_dd.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoxFourierIntegralBoundStatement
import Definitions.hex_fb.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicVectorIntegralProductStatement
import Definitions.hex_57.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteVectorMeasureIsAddHaarStatement
import Definitions.hex_bd.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCharacterRealPairingStatement
import Definitions.hex_36.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCutoffTranslateContDiffStatement
import Definitions.hex_8f.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportEtaOf
import Theorems.hex_ab.hex_9f.Thm_GlobalTheory_CompanionTheory_CutOff_cInf_prod
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows PositivityTheory.AdelicQuotientData GroundTheory.Automorphic.FourierWhittaker
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CutOff
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
namespace GlobalTheory.CompanionTheory.CutOff
theorem _root_.solution (h0 : PositivityTheory.jumpWindows.G0) (S : Finset (Pl E)) (a : GL (Fin k) (Cinf E))
    (u : ∀ w : Pl E, GL (Fin k) (w.adicCompletion E)) : cInf (glue S a u) = a := by
  have h0' := h0
  obtain ⟨hII, -⟩ := h0 E k
  rw [glue, map_mul, cInf_prod h0', hII, one_mul]
end GlobalTheory.CompanionTheory.CutOff
