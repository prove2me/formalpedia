-- Prove2me | solution 1 for Formalism.IndefR.NX.mem_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:35:12.236471+00:00
-- url     : https://prove2.me/submissions/8f0e192e-2249-4e63-bbc7-ef63608df766

import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
namespace Formalism.IndefR.NX
theorem _root_.solution {N : NData R H what₂} {u : G0g N} : u ∈ U N ↔
    ∀ kv : (Σ k : Fin 2, N.PlG k), (∀ a b : Fin R.r, b < a →
      ((u kv : GL (Fin R.r) (ZMod (H.g kv.1))) : Matrix (Fin R.r) (Fin R.r) (ZMod (H.g kv.1))) a b = 0) ∧
      ∀ a : Fin R.r, ((u kv : GL (Fin R.r) (ZMod (H.g kv.1))) : Matrix (Fin R.r) (Fin R.r) (ZMod (H.g kv.1))) a a = 1 :=
  Iff.rfl
end Formalism.IndefR.NX
