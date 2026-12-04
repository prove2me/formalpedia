-- Prove2me | solution 1 for Formalism.L2.Ker.KS.MM.thetaSeries_reindex_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:15:16.41222+00:00
-- url     : https://prove2.me/submissions/a5b4d698-5684-46c2-b61c-fd29eb74a0b9

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS Formalism.L2.Ker.KS.MM
open Formalism.MainNotions Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open Formalism.L2.Th1.F (cmTheta)
open Formalism.L2.Th1.GD (LocNorm)
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
namespace Formalism.L2.Ker.KS.MM
theorem _root_.solution (L : PeriodPair) (ω₀ : ℂ) (e : n' ≃ n) (x : n → ℂ) : F0 L ω₀ n' (rx e x) = F0 L ω₀ n x := by
  unfold F0 prodFn
  rw [← Equiv.prod_comp e]
  rfl
end Formalism.L2.Ker.KS.MM
