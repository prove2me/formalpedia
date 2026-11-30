-- Prove2me | solution 1 for QEC.Coding.BitTuring.UnaryArithmetic.ModularDot.input_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T08:16:51.802198+00:00
-- url     : https://prove2.me/submissions/f5135bd9-d55e-4907-bd74-3a49d1125200

import Definitions.hex_d9.hex_58.Def_QEC_Coding_BitTuring_UnaryModularSum
import Definitions.hex_2e.hex_e3.Def_QEC_Coding_BitTuring_UnaryFieldProjection
import Definitions.hex_3a.hex_66.Def_QEC_Coding_BitTuring_UnaryModularProduct
import Definitions.hex_fa.hex_eb.Def_QEC_Coding_BitTuring_UnaryInverseInput
import Mathlib.Tactic.Linarith
import Definitions.hex_ad.hex_f0.Def_QEC_Coding_BitTuring_UnaryModularDot
import Theorems.hex_21.hex_22.Thm_QEC_Coding_BitTuring_UnaryArithmetic_FieldProjection_stream_injective


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic QEC.Coding.BitTuring.UnaryArithmetic.ModularDot
open Turing
open FieldProjection
namespace QEC.Coding.BitTuring.UnaryArithmetic.ModularDot
theorem _root_.solution : Function.Injective input := by
  intro x y hh
  have he:=stream_injective hh
  cases x with
  | mk a b c d q=>
    cases y with
    | mk a' b' c' d' q'=>
      change [a,b,c,d,q.val]=[a',b',c',d',q'.val] at he
      simp only [List.cons.injEq] at he
      rcases he with ⟨rfl,rfl,rfl,rfl,hq,_⟩
      have hq':q=q':=Subtype.ext hq
      subst q';rfl
end QEC.Coding.BitTuring.UnaryArithmetic.ModularDot
