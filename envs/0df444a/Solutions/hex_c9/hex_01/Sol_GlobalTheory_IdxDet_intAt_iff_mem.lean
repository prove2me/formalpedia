-- Prove2me | solution 1 for GlobalTheory.IdxDet.intAt_iff_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:42:29.688201+00:00
-- url     : https://prove2.me/submissions/28c427f8-4d2e-49da-8c24-1b444e6becba

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeHasBasisAtEveryFinitePlace
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_d9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexMulVec
import Theorems.hex_a0.hex_69.Thm_GlobalTheory_LatBasisAt_algebraMap_ne_zero
import Theorems.hex_12.hex_fc.Thm_GlobalTheory_LatBasisAt_mem_locRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
open GlobalTheory GlobalTheory.IdxDet
open GlobalTheory.LatBasisAt
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.IdxDet
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) (a : E) : IntAt w a ↔ a ∈ locRing w := by
  rw [mem_locRing]
  constructor
  · rintro ⟨r, s, hs, h⟩
    have := algebraMap_ne_zero w hs
    exact ⟨r, s, hs, by rw [← h]; field_simp⟩
  · rintro ⟨r, s, hs, h⟩
    have := algebraMap_ne_zero w hs
    exact ⟨r, s, hs, by rw [h]; field_simp⟩
end GlobalTheory.IdxDet
