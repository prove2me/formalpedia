-- Prove2me | solution 2 for Formalism.UG.tensRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:48:23.410265+00:00
-- url     : https://prove2.me/submissions/7195ac9d-604a-4091-a967-a8a3f257305d

import Definitions.hex_9f.hex_d9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Actions
import Definitions.hex_85.hex_95.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LinSubstIsHomogeneous
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_a0.hex_b6.Def_Formalism_SatakeDualWeyl_NablaRepApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct
open Formalism Formalism.UG
theorem solution (O : Type) [CommRing O] (n : Type) [Fintype n] [DecidableEq n] (k : ℕ)
    (g : GL n O) : tensRep O n k g = tensAct O n k g := by 
  rfl
