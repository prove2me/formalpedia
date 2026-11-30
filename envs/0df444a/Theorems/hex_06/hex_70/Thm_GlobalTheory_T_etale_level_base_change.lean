-- Prove2me | Theorems.hex_06.hex_70.Thm_GlobalTheory_T_etale_level_base_change
-- name    : GlobalTheory.T.etale_level_base_change
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T23:26:56.678443+00:00
-- url     : https://prove2.me/theorems/067026c3-c6c0-5a91-87e6-071645ad5838
-- title:
--   T: etale level base change
-- statement:
--   The T construction uses the etale level base change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLevelBaseChange.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLevelBaseChange.lean#L7-L8

import Mathlib
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLevelPullback
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_57.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLevelBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etale_level_base_change : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ) (S : Scheme.{0}) (s : S ⟶ Sp R) (o : Obj b N s) (w0 : Ideal (𝓞 D.F)) (r : ℕ) (T T' : Over S) (l : D.La → (T ⟶ o.A)) (f : T' ⟶ T), IsEtLevOver o w0 r l → IsEtLevOver o w0 r (fun y => f ≫ l y) := by sorry
