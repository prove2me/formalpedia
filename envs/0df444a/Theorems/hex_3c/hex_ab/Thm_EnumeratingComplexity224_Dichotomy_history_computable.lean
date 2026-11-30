-- Prove2me | Theorems.hex_3c.hex_ab.Thm_EnumeratingComplexity224_Dichotomy_history_computable
-- name    : EnumeratingComplexity224.Dichotomy.history_computable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:56:47.586984+00:00
-- url     : https://prove2.me/theorems/3cabf9b2-37eb-50ac-9a36-a9ee1a7aa8cb
-- title:
--   The cylinder table of the slow process is computable
-- statement:
--   For fixed machine codes $M^*$ and $P^*$, the following map is computable:
--
--   $$(k,l,t)\ \longmapsto\ \text{the stage-}t\text{ table of the process } N_{k,l}.$$
--
--   The table lists, for each rank-$t$ cylinder, the slow ant's position, its frozen flag and its event flags. Computability refers to the natural number encoding of the table. This is the content of Remark 15: the machine $N$ stores only this finite table.
-- source:
--   Shekhovtsov, Vereshchagin, Zakharov, Enumerating Complexity Revisited, STOC 2027 submission #224, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/224.pdf, Lemma 14(b), p.8 ("the process is computable given k and l") and Remark 15

import Definitions.hex_fc.hex_8a.Def_EnumeratingComplexity224_Dichotomy_Process

namespace EnumeratingComplexity224.Dichotomy

theorem history_computable (m p : Machine) :
    Computable (fun z : ℕ × ℕ × ℕ =>
      Encodable.encode (history m p z.1 z.2.1 z.2.2)) := by sorry

end EnumeratingComplexity224.Dichotomy
