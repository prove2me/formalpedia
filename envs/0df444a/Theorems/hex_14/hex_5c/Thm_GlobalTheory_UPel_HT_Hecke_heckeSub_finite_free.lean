-- Prove2me | Theorems.hex_14.hex_5c.Thm_GlobalTheory_UPel_HT_Hecke_heckeSub_finite_free
-- name    : GlobalTheory.UPel.HT.Hecke.heckeSub_finite_free
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:40:12.743891+00:00
-- url     : https://prove2.me/theorems/145c9fa6-1cf2-51b0-91c1-e71ad9580481
-- title:
--   Hecke: hecke Sub finite free
-- statement:
--   The Hecke construction uses the hecke Sub finite free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeSubFiniteFree.lean#L7-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeSubFiniteFree.lean#L7-L39

import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_e0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeSubFiniteFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke

theorem GlobalTheory.UPel.HT.Hecke.heckeSub_finite_free : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R] (b : Base D R) (g : D.La →ₗ[D.O] D.La) (k N : ℕ), 0 < k → 0 < N → k.Coprime p → N.Coprime p → ∀ (S : Scheme.{0}) (s : S ⟶ Sp R) (o : Obj b (N * k) s), Finite (GlobalTheory.UPel.HT.Hecke.heckeSub o g N) ∧ ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (x : Sp κ ⟶ S) (h : 𝟙_ (Over S) ⟶ o.A), h ∈ GlobalTheory.UPel.HT.Hecke.heckeSub o g N → toUnit (Over.mk x) ≫ h = 1 → h = 1 := by sorry
