-- Prove2me | Theorems.hex_2d.hex_21.Thm_QDeformedDiscreteRicci_em_triangle_concavity_excess
-- name    : QDeformedDiscreteRicci.em_triangle_concavity_excess
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:07:12.280562+00:00
-- url     : https://prove2.me/theorems/2d21fd85-6da9-5ce3-8f45-c4a676158eb0
-- title:
--   Em triangle concavity excess: (23) Exact triangle Bochner concavity excess identity (scaled by 2):
-- statement:
--   (23) Exact triangle Bochner concavity excess identity (scaled by 2):
--       (c - th_ab)*u^2 + 2*th_ab*u^2 = (c + th_ab)*u^2 >= th_ab*u^2 for c >= 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QDeformedDiscreteRicci.em_triangle_concavity_excess` from `lean/QDeformedDiscreteRicci.lean` (`ARR-2026-2FM5E5PEK29KRRG5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Bakry-Emery and Lin-Lu-Yau Curvatures, Erbar-Maas Entropic Lower Bounds, and the Lichnerowicz Chasm Across All Five q-Deformed Classical Association Schem", AIRR.SCIENCE record ARR-2026-2FM5E5PEK29KRRG5, https://airr.science/papers/ARR-2026-2FM5E5PEK29KRRG5/ â€” lean/QDeformedDiscreteRicci.lean#L439-L456

theorem QDeformedDiscreteRicci.em_triangle_concavity_excess (c th_ab u : Int) (hc : 0 ≤ c) :
    (c - th_ab) * (u * u) + 2 * th_ab * (u * u) = (c + th_ab) * (u * u)
      ∧ th_ab * (u * u) ≤ (c + th_ab) * (u * u) := by sorry
