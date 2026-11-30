-- Prove2me | solution 1 for GlobalTheory.LFun.InertChart.conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:15:20.89385+00:00
-- url     : https://prove2.me/submissions/3a0e7de7-69cd-4fd6-982e-d7de5cbac1a2

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_4b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMemIntegralUnitaryDoubleCosetOfGLnDoubleC
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Theorems.hex_92.hex_5b.Thm_GlobalTheory_LFun_InertChart_toCompl_mem
import Theorems.hex_21.hex_ab.Thm_GlobalTheory_LFun_InertChart_mem_intLoc_iff
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_41.hex_d4.Thm_GlobalTheory_AdelicU_sigR_mem_intLoc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
open GlobalTheory.LFun.InertChart
variable {σ : E →ₐ[F] E}
variable {h : w.under (𝓞 F) = v} {c : w.adicCompletion E →+* w.adicCompletion E}
namespace GlobalTheory.LFun.InertChart
theorem _root_.solution (hw : IsInertAt F E v w) (hc : IsConjAt σ h c) {x : w.adicCompletion E} (hx : x ∈ Ov E w) :
    c x ∈ Ov E w := by
  obtain ⟨y, rfl⟩ := toCompl_surjective h x
  rw [hc]
  exact toCompl_mem h (sigR_mem_intLoc σ ((mem_intLoc_iff hw h y).2 hx))
end GlobalTheory.LFun.InertChart
