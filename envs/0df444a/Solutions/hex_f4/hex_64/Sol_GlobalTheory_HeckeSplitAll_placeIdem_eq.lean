-- Prove2me | solution 1 for GlobalTheory.HeckeSplitAll.placeIdem_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:19:38.684874+00:00
-- url     : https://prove2.me/submissions/a0bb7a6e-14e4-430a-816c-e3d1eabc3505

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetNormOne
import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Definitions.hex_25.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitChar
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Theorems.hex_c8.hex_24.Thm_Formalism_IndefR_Fin_U1_fa_ext
import Theorems.hex_52.hex_7c.Thm_Formalism_IndefR_Fin_U1_pairA_eq_iff
import Theorems.hex_bb.hex_9b.Thm_Formalism_IndefR_Fin_U1_single_ne
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Fin_U1_single_self
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Topology Filter
open Formalism.IndefR.Fin.U1 GlobalTheory.HeckeSplitAll.Approx
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeSplitAll
variable {D : D7}
namespace GlobalTheory.HeckeSplitAll
theorem _root_.solution {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F} (h : IsPlaceIdem D v ε) : ε = epv v := by
  obtain ⟨α, rfl, h1, h2⟩ := h
  rw [epv, pairA_eq_iff]
  refine ⟨rfl, fa_ext fun w => ?_⟩
  by_cases hw : w = v
  · subst hw; rw [single_self]; exact h1
  · rw [single_ne _ hw]; exact h2 w hw
end GlobalTheory.HeckeSplitAll
