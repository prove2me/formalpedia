-- Prove2me | solution 1 for GlobalTheory.PhaseReal.theta_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:19:13.171823+00:00
-- url     : https://prove2.me/submissions/e3e5b9c4-9e0c-4119-bfa2-99bd21ca7d00

import Mathlib
import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_00.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelHeisenbergPhaseEqCexpRealPoints
import Theorems.hex_7e.hex_f9.Thm_GlobalTheory_PhaseReal_infPart_cA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9d.hex_0f.Thm_Formalism_MainNotions_UnusedSlot34_isCMExt_D
import Theorems.hex_97.hex_71.Thm_GlobalTheory_FockCompare_SymplVal_trace_tensor
import Theorems.hex_73.hex_71.Thm_GlobalTheory_Mem_VolExists_infEmb_sigR
import Theorems.hex_23.hex_33.Thm_GlobalTheory_Mem_VolInfIso_infEmb_sigR
import Theorems.hex_39.hex_67.Thm_GlobalTheory_SelfDualLatticeCompare_trace_tensor
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.MixedTerm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.PhaseReal
variable {D : D7}
namespace GlobalTheory.PhaseReal
theorem _root_.solution (θ : InfFam D) (hθ : IsInfFam θ) (ρ : D.what₂.Tau) (t : AE D) :
    θ ρ (fstA D.host.F (Algebra.trace (AF D.host.F) (AE D) t) ⊗ₜ[D.host.F] (1 : D.host.E)) =
      ((2 * (θ ρ (infPart D t)).re : ℝ) : ℂ) := by
  have hcm := Formalism.MainNotions.UnusedSlot34.isCMExt_D D
  have hA : algebraMap (AF D.host.F) (AE D) (Algebra.trace (AF D.host.F) (AE D) t) = t + cA D t :=
    GlobalTheory.SelfDualLatticeCompare.trace_tensor (AF D.host.F) hcm t
  have hB := congrArg (infPart D) hA
  rw [map_add, infPart_cA] at hB
  have hC : infPart D (algebraMap (AF D.host.F) (AE D) (Algebra.trace (AF D.host.F) (AE D) t)) =
      fstA D.host.F (Algebra.trace (AF D.host.F) (AE D) t) ⊗ₜ[D.host.F] (1 : D.host.E) := rfl
  rw [← hC, hB, map_add, GlobalTheory.Mem.VolExists.infEmb_sigR hcm (hθ ρ), Complex.add_conj]
end GlobalTheory.PhaseReal
