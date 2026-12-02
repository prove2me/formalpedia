-- Prove2me | Theorems.hex_24.hex_59.Thm_TuranStability_ErdosSimonovits_stability
-- name    : TuranStability.ErdosSimonovits.stability
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:05:59.902611+00:00
-- url     : https://prove2.me/theorems/2459d718-639b-5d46-944b-fdf17d396a07
-- title:
--   Erdos Simonovits: stability
-- statement:
--   **Erdős–Simonovits stability theorem.** Let `L` be a finite graph that is
--   `(p + 1)`-colourable. For every `ε > 0` there are `δ > 0` and `n₀` such that every graph `G` on
--   `n ≥ n₀` vertices that does not contain `L` and has at least `(1 - 1/p) n² / 2 - δ n²` edges
--   differs from some complete `p`-partite graph on the same vertices in at most `ε n²` edges.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/StabilityGeneral.lean#L98-L188
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/StabilityGeneral.lean#L98-L188

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi
public import Definitions.hex_25.hex_ed.Def_TuranStability_CliqueRemoval
public import Definitions.hex_bc.hex_ba.Def_TuranStability_Embedding
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open ErdosSimonovits

theorem TuranStability.ErdosSimonovits.stability {β : Type} [Finite β] (L : SimpleGraph β) {p : ℕ} (hp : 0 < p)
    (hL : L.Colorable (p + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] (G : SimpleGraph W), n₀ ≤ card W →
      ¬ L.IsContained G →
      (1 - 1 / (p : ℝ)) * (card W : ℝ) ^ 2 / 2 - δ * (card W : ℝ) ^ 2 ≤ G.edgeSet.ncard →
      ∃ f : W → Fin p,
        ((symmDiff G ((⊤ : SimpleGraph (Fin p)).comap f)).edgeSet.ncard : ℝ) ≤
          ε * (card W : ℝ) ^ 2 := by sorry

alias «ErdosSimonovits».«stability» := TuranStability.ErdosSimonovits.stability
