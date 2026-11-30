-- Prove2me | Theorems.hex_2f.hex_4b.Thm_WatsonPseudodeterminism_MASeparation_LB_card_slice_struct_mono
-- name    : WatsonPseudodeterminism.MASeparation.LB.card_slice_struct_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:39.375129+00:00
-- url     : https://prove2.me/theorems/2f4bff0f-14b7-5679-8d19-8e25a49402c4
-- title:
--   Structured slices grow when ones become zeros
-- statement:
--   Let $s$ be a structure and $z,z'\in\{0,1\}^m$ both agree with $c$, where $z'\le z$ coordinatewise ($z'_i=1\Rightarrow z_i=1$). Then
--   $$|S^{a,b}_z|\le|S^{a,b}_{z'}|,$$
--   because the inner-product gadget has $|g^{-1}(1)|\le|g^{-1}(0)|$.
-- source:
--   Watson, Pseudodeterminism and MA != NP^BPP in Communication Complexity, STOC 2027 submission #13, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/13.pdf, §2.2 (p. 7) and the safe iteration of §4 (p. 14)

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace WatsonPseudodeterminism.MASeparation.LB

open WatsonPseudodeterminism.MASeparation

/-- Turning ones of z into zeros on free blocks does not shrink the structured slice,
since |g^{-1}(1)| ≤ |g^{-1}(0)|. -/
theorem card_slice_struct_mono (h m : ℕ) (s : GadgetStructure h m) (z z' : Fin m → Bool)
    (hz : s.Agrees z) (hz' : s.Agrees z') (hle : ∀ i, z' i = true → z i = true) :
    ((slice s.rectangle z).card : ℝ) ≤ ((slice s.rectangle z').card : ℝ) := by sorry

end WatsonPseudodeterminism.MASeparation.LB
