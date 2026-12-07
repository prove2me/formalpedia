-- Prove2me | Theorems.hex_1c.hex_a7.Thm_Antidistinguishability_qutrit_stereographic_norm_identity
-- name    : Antidistinguishability.qutrit_stereographic_norm_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:48:02.225631+00:00
-- url     : https://prove2.me/theorems/1ca71828-ce37-5d18-bd46-cb58b149855e
-- title:
--   Qutrit Stereographic Normalization Identity on $S^2$
-- statement:
--   For arbitrary integers $u, v \in \mathbb{Z}$, the rational stereographic parameterization of unit real qutrit vectors satisfies the exact Pythagorean identity:
--
--   $$(1 - u^2 - v^2)^2 + (2u)^2 + (2v)^2 \;=\; (1 + u^2 + v^2)^2.$$
--
--   This guarantees exact rational normalization of the real qutrit ensembles used in the $n=4$ and $n=5$ witnesses.
--
--   **Formalization Note** Standalone integer identity (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L538-L557

theorem Antidistinguishability.qutrit_stereographic_norm_identity (u v : Int) :
    (1 - u * u - v * v) * (1 - u * u - v * v) + (2 * u) * (2 * u) + (2 * v) * (2 * v)
      = (1 + u * u + v * v) * (1 + u * u + v * v) := by sorry
