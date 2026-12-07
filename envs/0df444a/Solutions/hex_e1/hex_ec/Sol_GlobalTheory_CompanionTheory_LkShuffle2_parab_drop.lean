-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LkShuffle2.parab_drop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:24:41.024817+00:00
-- url     : https://prove2.me/submissions/31548368-a9b8-4b1d-801f-247a5b06ce38

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_ed.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProductStatement
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_43.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SocleOfMultiplicityOne
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientOfEquiv
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_96.hex_e7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_DerivativeCuspidalPairLength
import Theorems.hex_91.hex_32.Thm_GlobalTheory_CompanionTheory_LkShuffle2_stdBlocks_drop
import Theorems.hex_81.hex_fb.Thm_GlobalTheory_CompanionTheory_LkShuffle2_exists_index

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LkShuffle2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r c N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (ι : Fin r ↪o Fin c) (b : Fin c → ℕ) (hb : ∑ j, b j = N) (hb' : ∑ i, b (ι i) = N)
  (hz : ∀ j, (¬ ∃ i, ι i = j) → b j = 0)
include hz
namespace GlobalTheory.CompanionTheory.LkShuffle2
theorem _root_.solution : parab k (stdBlocks b hb) = parab k (stdBlocks (fun i => b (ι i)) hb') := by
  have hE := stdBlocks_drop ι b hb hb' hz
  ext g
  rw [mem_parab_iff, mem_parab_iff]
  constructor
  · intro h a a' x x' hlt
    rw [← hE, ← hE]
    exact h _ _ x x' (ι.lt_iff_lt.2 hlt)
  · intro h a a' x x' hlt
    obtain ⟨a, rfl⟩ := exists_index ι b hz x
    obtain ⟨a', rfl⟩ := exists_index ι b hz x'
    rw [hE, hE]
    exact h _ _ x x' (ι.lt_iff_lt.1 hlt)
end GlobalTheory.CompanionTheory.LkShuffle2
