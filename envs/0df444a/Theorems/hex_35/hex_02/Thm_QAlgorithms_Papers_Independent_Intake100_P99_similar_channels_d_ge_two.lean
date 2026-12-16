-- Prove2me | Theorems.hex_35.hex_02.Thm_QAlgorithms_Papers_Independent_Intake100_P99_similar_channels_d_ge_two
-- name    : QAlgorithms.Papers.Independent.Intake100.P99.similar_channels_d_ge_two
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:05:57.367156+00:00
-- url     : https://prove2.me/theorems/3502de13-d637-5aec-ac99-8326403d5007
-- title:
--   Lemma 4 similar dilations: input dimension at least two
-- statement:
--   Lemma 4 of the paper for input dimension $d\ge2$ and any positive output
--   dimension $t$: channels $E_0,E_1$ from a $d$-dimensional input system to a
--   $t$-dimensional output system with diamond distance less than $\varepsilon$
--   admit dilations $U_0,U_1$ on a common environment of dimension $d\cdot t$
--   satisfying `specNorm (U0 - U1)^2 < d * epsilon`.
-- source:
--   Gottesman--Lo--Luetkenhaus--Preskill, arXiv:quant-ph/0212066v3, PDF p.14, Lemma 4 and Appendix A pp.20--21; formalized in Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P99.

import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

noncomputable section

open scoped Matrix ComplexConjugate BigOperators

namespace QAlgorithms.Papers.Independent.Intake100.P99

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P69 (diamond)

open QAlgorithms.Papers.Independent.Dependency50.P48 (IsDilation receiver)

theorem similar_channels_d_ge_two
    (d t : ℕ) (hd : 2 ≤ d) (ht : 0 < t)
    (E0 E1 : Superop (Fin d) (Fin t))
    (hE0 : IsChannel E0) (hE1 : IsChannel E1)
    (epsilon : ℝ) (hclose : diamond (E0 - E1) < epsilon) :
    ∃ U0 U1 : Matrix (Fin t × Fin (d * t)) (Fin d) ℂ,
      IsDilation U0 ∧ receiver U0 = E0 ∧
      IsDilation U1 ∧ receiver U1 = E1 ∧
      specNorm (U0 - U1) ^ 2 < (d : ℝ) * epsilon := by
  sorry

end QAlgorithms.Papers.Independent.Intake100.P99

end
