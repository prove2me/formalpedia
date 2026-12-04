-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_monicOf_eq_iff_3e19d0918942
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:09.17603+00:00
-- url     : https://prove2.me/submissions/0acf77a0-5114-4907-ba1d-0d3aec2cfbf1

import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
import Definitions.hex_9a.hex_91.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeL
import Theorems.hex_a5.hex_31.Thm_Formalism_CyclotomicNorms_Sqf_coeff_monicOf_lt
import Theorems.hex_90.hex_27.Thm_Formalism_CyclotomicNorms_Sqf_monicOf_coeffs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)
variable (K : Type) [Field K] [CharZero K]
variable (Lb : Lbl H) (what₂ : Rows.Data R) (h : NHyp H what₂)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution {k : Fin 2} (f : (ZMod (H.g k))[X]) (hm : f.Monic) (hd : f.natDegree = R.r)
    (a : Fin R.r → ZMod (H.g k)) : Formalism.CyclotomicNorms.monicOf a = f ↔ a = fun i : Fin R.r => f.coeff i := by
  constructor
  · intro e
    funext i
    rw [← e, Formalism.CyclotomicNorms.Sqf.coeff_monicOf_lt]
  · intro e
    rw [e]
    exact Formalism.CyclotomicNorms.Sqf.monicOf_coeffs f hm hd
end Formalism.BasicNotions.Examples₂.NZ
