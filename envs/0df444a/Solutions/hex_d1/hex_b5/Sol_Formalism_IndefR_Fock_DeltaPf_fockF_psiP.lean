-- Prove2me | solution 1 for Formalism.IndefR.Fock.DeltaPf.fockF_psiP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:51:53.416439+00:00
-- url     : https://prove2.me/submissions/abdc6b5e-1cf9-4b4f-8e5e-849a1eefc7c1

import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
import Theorems.hex_82.hex_70.Thm_Formalism_IndefR_Fock_DeltaPf_fockF_rename
import Theorems.hex_09.hex_56.Thm_Formalism_IndefR_Fock_DeltaPf_fockF_map_rat
import Theorems.hex_76.hex_ac.Thm_Formalism_IndefR_Fock_DeltaPf_cornerInclusion_injective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DeltaPf
open Formalism.REAL
variable {D : D7} {m n : ℕ}
namespace Formalism.IndefR.Fock.DeltaPf
theorem _root_.solution (τ : D.what₂.Tau) {P : ℕ} (hm : P ≤ m) (hn : P ≤ n) (x : MvPolynomial (Fin P × Fin P) ℚ) :
    fockF (psiP τ hm hn x) (psiP τ hm hn x) = ((Formalism.GradedWeylDivisibility.fockQ x x : ℝ) : ℂ) := by
  show fockF (rename (iotaP τ hm hn) (map (algebraMap ℚ ℂ) x)) (rename (iotaP τ hm hn) (map (algebraMap ℚ ℂ) x)) = _
  rw [fockF_rename (cornerInclusion_injective τ hm hn), fockF_map_rat]
end Formalism.IndefR.Fock.DeltaPf
