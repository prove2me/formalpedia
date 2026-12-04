-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTie.idemNT_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:28:43.113296+00:00
-- url     : https://prove2.me/submissions/728c0e1a-c6d5-4163-b701-ca346dcd05c6

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_a6.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_AFTransport
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTie
open NumberField IsDedekindDomain
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.AlTie
theorem _root_.solution {R S : Type} [Ring R] [Ring S] (f : R →+* S) (g : S →+* R) (h : ∀ x, g (f x) = x) :
    IdemNT R → IdemNT S := by
  rintro ⟨x, hx, h0, h1⟩
  refine ⟨f x, by rw [← map_mul, hx], fun hz => h0 ?_, fun hz => h1 ?_⟩
  · rw [← h x, hz, map_zero]
  · rw [← h x, hz, map_one]
end Formalism.L2.SG.Pf.AlTie
