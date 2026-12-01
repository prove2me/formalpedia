-- Prove2me | Theorems.hex_37.hex_c2.Thm_APFB02_listed_distinction_varies_at_fixed_family
-- name    : APFB02.listed_distinction_varies_at_fixed_family
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-01T03:53:52.661009+00:00
-- url     : https://prove2.me/theorems/37c21300-4514-5f68-9b46-c5e08af8ecc7
-- title:
--   An additional listed distinction can vary with the family fixed
-- statement:
--   In one context, prescribe the sides of any finite list of B02 distinctions. For any further listed distinction outside that family, two potential states realize all the prescribed sides: the further distinction is false in one state and true in the other. Consequently a reading determined by those family members cannot itself be a further listed distinction of that context.
-- source:
--   Foundation Inputs revision 2026-11-28.1, SHA256 4ef699503e98598357e5f143f7d0022e40121941678b9cd24052d47010709f80. B02, second sentence, using both sentences in the canonical input f9a6d749-0b2d-4546-ab2f-a077784e6839. This is a consequence on potential states of the original context.

import Definitions.hex_f9.hex_a6.Def_APF_B02_DeclaredInput_r2_whole_proposed

set_option autoImplicit false
open APFB02
universe uG uX uQ uP uR

theorem APFB02.listed_distinction_varies_at_fixed_family
    {Context : Type uG} {X : Context → Type uX} {Q : Context → Type uQ}
    {P : Context → Type uP} {Record : Context → Type uR}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop)
    (hB02 : B02SourceMeaning_r2_whole Cont Delta maintained sufficient usesToRealize)
    (g : Context) (members : List {d : X g → Bool // Delta g d})
    (r : {d : X g → Bool // Delta g d}) (hr : r ∉ members)
    (sides : {d : X g → Bool // Delta g d} → Bool) :
    ∃ x y : X g, r.val x = false ∧ r.val y = true ∧
      ∀ d ∈ members, d.val x = sides d ∧ d.val y = sides d := by sorry
