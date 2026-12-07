-- Prove2me | solution 2 for Formalism.MainNotions.GL3Theta.G1.ePhI_fin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:22:48.194541+00:00
-- url     : https://prove2.me/submissions/af65019c-11f3-4756-aa7f-ecce7d6429e3

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Theta
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric
theorem solution {p : ℕ} [Fact p.Prime] (g : G1 p) (r : ℕ) :
    g.ePhI (Fin r) = ePh g.lam g.abelian₂ g.C g.wq r := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
