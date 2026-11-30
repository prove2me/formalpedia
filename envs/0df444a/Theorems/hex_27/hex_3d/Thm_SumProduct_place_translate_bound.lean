-- Prove2me | Theorems.hex_27.hex_3d.Thm_SumProduct_place_translate_bound
-- name    : SumProduct.place_translate_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T00:43:14.511186+00:00
-- url     : https://prove2.me/theorems/273d6093-7cfa-440f-9781-ddfbaa4c2deb
-- title:
--   Sum Product: place translate bound
-- statement:
--   Elements of the translated box `n + B⁺(r)` have every archimedean absolute value in
--   `[n - r, n + r]`. This is the additive-box geometry behind both the directness of `A = G·P`
--   and the sumset bound in Lemma 4.1.
--
--   Source: https://github.com/mathlib-initiative/sum_product/blob/80e4127a67742659d521466204c6d2d7e0ca2b3f/SumProduct/Construction.lean#L35-L51
-- source:
--   https://github.com/mathlib-initiative/sum_product/blob/80e4127a67742659d521466204c6d2d7e0ca2b3f/SumProduct/Construction.lean#L35-L51

import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
import Definitions.hex_e1.hex_b5.Def_SumProduct_GoldenRatio
import Definitions.hex_65.hex_0c.Def_SumProduct_UnitSeparation
import Definitions.hex_2f.hex_af.Def_SumProduct_Martinet
import Definitions.hex_0b.hex_ee.Def_SumProduct_AdditiveCount
import Definitions.hex_99.hex_51.Def_SumProduct_MultiplicativeCount
import Definitions.hex_e6.hex_ca.Def_SumProduct_RegulatorBound
import Definitions.hex_f7.hex_c7.Def_SumProduct_Construction
set_option autoImplicit true
open scoped NumberField
open Pointwise
open SumProduct

theorem SumProduct.place_translate_bound {K : Type*} [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) (n : ℕ) {r : ℝ} {b : 𝓞 K} (hb : b ∈ boxAdd K r) :
    (n : ℝ) - r ≤ w (((n : 𝓞 K) + b : 𝓞 K) : K) ∧
      w (((n : 𝓞 K) + b : 𝓞 K) : K) ≤ (n : ℝ) + r := by sorry
