-- Prove2me | solution 2 for Formalism.IndefR.NX.psiUOf_eq_psiUPl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:54:06.277089+00:00
-- url     : https://prove2.me/submissions/f4e78771-e54d-4328-939a-3b6a83af4866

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
theorem solution (N : NData R H what₂) {K : Type} [Field K] (ξ : ∀ kv : (Σ k : Fin 2, N.PlG k), ZMod (H.g kv.1))
    (θ : ∀ k : Fin 2, Multiplicative (ZMod (H.g k)) →* Kˣ) :
    psiUOf N ξ θ = psiUPl N (thXi (fun kv : (Σ k : Fin 2, N.PlG k) => H.g kv.1) ξ (fun kv => θ kv.1)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
