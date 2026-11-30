-- Prove2me | solution 1 for Formalism.L2.Pj.isBC_regroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:37:28.503889+00:00
-- url     : https://prove2.me/submissions/976d6b51-0d84-47e7-b2a0-579a6d1ddde6

import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Theorems.hex_2e.hex_37.Thm_Formalism_L2_Pj_evR_sum_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F) {r : ℕ}
namespace Formalism.L2.Pj
theorem _root_.solution [Algebra c.F c'.F] (halg : algebraMap c.F c'.F = incF c c' hle) {m d : ℕ}
    {f' : Rul Xo c'} {as : Fin m → c'.F} {gs : Fin m → Rul Xo c} (hBC : IsBC hle f' as gs)
    (B : Module.Basis (Fin d) c.F c'.F) :
    IsBC hle f' (fun j => B j) (fun j => ∑ i, (B.repr (as i) j) • gs i) := by
  intro S _ _ _ h y
  have h' : ∀ a : c.F, algebraMap c'.F S (incF c c' hle a) = algebraMap c.F S a := h
  rw [hBC S h y]
  simp_rw [evR_sum_smul, ← h', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← B.sum_repr (as i)]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, halg, map_mul]
  ring
end Formalism.L2.Pj
