-- Prove2me | solution 1 for Formalism.L2.KerInert.ReBase.isLTNorm_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T02:29:49.033549+00:00
-- url     : https://prove2.me/submissions/71f35e99-4a21-4208-a4ed-c8cd16a45ebb

import Definitions.hex_4a.hex_35.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementReBase
import Definitions.hex_91.hex_2a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HalfTorsionNotMemCmLattice
import Definitions.hex_80.hex_22.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_KappaSelfDualFourthPowerLattice
import Definitions.hex_35.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IsTorsionPointStandardCM
import Definitions.hex_e4.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ReBase
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_84.hex_87.Thm_Formalism_L2_Th1_F_latticeOnly
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.MainNotions Formalism.L2.Ker
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (CmOK cmL matH stdH stdLat pow4 imgLat relIdx StdData Th alphaQ kernel4 tens4 stdChar)
open Formalism.L2.Th1.Top (IsLTNorm)
open Formalism.L2.KerInert.ReBase
namespace Formalism.L2.KerInert.ReBase
theorem _root_.solution {L L' : PeriodPair} (h : L.lattice = L'.lattice) (l : ℕ) [Fact l.Prime] (ι : ℂ ≃+* ℂ_[l])
    (g2 g3 s2 ε : MaximalUnramifiedExtension l) : IsLTNorm l L ι g2 g3 s2 ε ↔ IsLTNorm l L' ι g2 g3 s2 ε := by
  obtain ⟨-, -, -, -, hs, -, -, h2, h3⟩ := Formalism.L2.Th1.F.latticeOnly L L' h
  unfold IsLTNorm
  rw [h2, h3, hs]
end Formalism.L2.KerInert.ReBase
