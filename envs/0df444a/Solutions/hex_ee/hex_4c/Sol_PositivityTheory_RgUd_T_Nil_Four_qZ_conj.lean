-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Four.qZ_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:09:21.319518+00:00
-- url     : https://prove2.me/submissions/456f3560-3960-4096-988e-ab32595bf959

import Definitions.hex_0d.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseP
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_83.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_ContinuousQZ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.T.Nil.Four
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) {g : GL (Fin n) k} (hg : g ∈ Gz Z)
    (x : Matrix (Fin n) (Fin n) k) : qZ Z (g.val * x * g⁻¹.val) = qZ Z x := by
  funext i
  unfold qZ
  have hb := hg _ ((Module.finBasis k Z) i).2
  set b : Matrix (Fin n) (Fin n) k := ((Module.finBasis k Z) i : Matrix (Fin n) (Fin n) k)
  have h1 : b * (g.val * x * g⁻¹.val) = g.val * (b * x) * g⁻¹.val := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hb, Matrix.mul_assoc g.val b x]
  rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have h2 : g⁻¹.val * g.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [h2, Matrix.one_mul]
end PositivityTheory.RgUd.T.Nil.Four
