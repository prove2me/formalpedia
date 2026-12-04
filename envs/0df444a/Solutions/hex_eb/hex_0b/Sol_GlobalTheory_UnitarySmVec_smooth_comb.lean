-- Prove2me | solution 1 for GlobalTheory.UnitarySmVec.smooth_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:05:30.792094+00:00
-- url     : https://prove2.me/submissions/141f1efa-ae5c-4a40-bab8-216187c2e64b

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
import Theorems.hex_8a.hex_ef.Thm_GlobalTheory_UnitarySmVec_smooth_smul
import Theorems.hex_0b.hex_b8.Thm_GlobalTheory_UnitarySmVec_smooth_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitarySmVec
open Filter Topology
variable {n : ℕ} {Hm : Mt n} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mt n → (H →L[ℂ] H)}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace GlobalTheory.UnitarySmVec
theorem _root_.solution (a : ℂ) {x y z : H} (hx : SmoothVec (lieH Hm) σ x) (hy : SmoothVec (lieH Hm) σ y)
    (hz : SmoothVec (lieH Hm) σ z) : SmoothVec (lieH Hm) σ (a • (x - y) - z) :=
  smooth_sub (smooth_smul a (smooth_sub hx hy)) hz
end GlobalTheory.UnitarySmVec
