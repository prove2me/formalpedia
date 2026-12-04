-- Prove2me | solution 1 for Formalism.IndefR.Cx.CxData.zetaOK_of_miUnit2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:14:54.287468+00:00
-- url     : https://prove2.me/submissions/ce664af0-3250-42cc-a796-0b344609abd4

import Mathlib
import Definitions.hex_14.hex_4d.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfHypotheses
import Definitions.hex_d9.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfUnitHypotheses
import Theorems.hex_75.hex_d0.Thm_Formalism_IndefR_Cx_CxData_vw_eq_zero_of_pow
import Theorems.hex_ef.hex_58.Thm_Formalism_IndefR_Cx_CxData_zetaOf_not
import Theorems.hex_60.hex_9d.Thm_Formalism_IndefR_Cx_CxData_zetaOf_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
variable {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (cv : CrdV A)
namespace Formalism.IndefR.Cx.CxData
theorem _root_.solution {d : X.MIDat fc} (hU : X.MIUnit2 d) : X.ZetaOK (X.zetaOf d) := by
  refine ⟨fun u => ?_, fun u t => ?_, fun u w => ?_⟩
  · have h : ∃ k : K, Bs.v0.embedding k = d.ζC u Bs.μ0 := ⟨1, by rw [map_one, hU.2.2.2 u]⟩
    apply Bs.v0.embedding.injective
    rw [X.zetaOf_spec u Bs.μ0 h, hU.2.2.2 u, map_one]
  · by_cases h : ∃ k : K, Bs.v0.embedding k = d.ζC u t
    · intro h0
      have h' := X.zetaOf_spec u t h
      rw [h0, map_zero] at h'
      exact hU.2.2.1.1 u t h'.symm
    · rw [X.zetaOf_not u t h]
      exact one_ne_zero
  · by_cases h : ∃ k : K, Bs.v0.embedding k = d.ζC u (X.μ w)
    · exact hU.2.2.1.2 u w _ (X.zetaOf_spec u (X.μ w) h)
    · rw [X.zetaOf_not u (X.μ w) h]
      exact vw_eq_zero_of_pow one_pos (one_pow 1) w
end Formalism.IndefR.Cx.CxData
