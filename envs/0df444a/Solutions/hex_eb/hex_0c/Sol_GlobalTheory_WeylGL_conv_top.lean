-- Prove2me | solution 1 for GlobalTheory.WeylGL.conv_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:24:05.583188+00:00
-- url     : https://prove2.me/submissions/3cb34bc0-c6d4-48ec-b8d3-5767829e1b85

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTermStatement
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Theorems.hex_80.hex_58.Thm_GlobalTheory_WeylGL_mem_doset
import Theorems.hex_38.hex_a9.Thm_GlobalTheory_WeylGL_dosetInd_of_mem
import Theorems.hex_12.hex_1f.Thm_Formalism_UG_Final_ConvCount
import Theorems.hex_66.hex_e7.Thm_Formalism_UG_Final_DosetIndMem
import Theorems.hex_a2.hex_8f.Thm_Formalism_UG_P_dosetInd_of_mem
import Theorems.hex_f7.hex_3b.Thm_Formalism_UG_P_finite_supp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.WeylGL
variable {G : Type} [Group G] {K : Subgroup G}
namespace GlobalTheory.WeylGL
theorem _root_.solution (hK : IsCommensurated K) (a b : G) : conv K (dosetInd ℂ K a) (dosetInd ℂ K b) (a * b) ≠ 0 := by
  rw [Final.ConvCount G K ℂ hK, Nat.cast_ne_zero, Nat.card_ne_zero]
  constructor
  · obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul K a
    refine ⟨⟨(a : G ⧸ K), mem_doset.2 ⟨1, K.one_mem, κ, κ.2, by rw [hκ, one_mul]⟩,
      mem_doset.2 ⟨κ⁻¹, K.inv_mem κ.2, 1, K.one_mem, ?_⟩⟩⟩
    rw [hκ]; group
  · refine Set.Finite.to_subtype
      ((Formalism.UG.P.finite_supp K hK _ (Final.DosetIndMem G K ℂ a)).subset fun x hx => ?_)
    show dosetInd ℂ K a x.out ≠ 0
    rw [dosetInd_of_mem (mem_doset.1 hx.1)]; exact one_ne_zero
end GlobalTheory.WeylGL
