-- Prove2me | Theorems.hex_2c.hex_aa.Thm_P2M_GlobalTheory_LevDict_htLevelAct___c342760966f4
-- name    : P2M_GlobalTheory_LevDict_htLevelAct___c342760966f4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:01:23.63498+00:00
-- url     : https://prove2.me/theorems/2caa7fc8-5d5b-5264-9a08-e17c8f410a44
-- title:
--   P2 M Global Theory Lev Dict ht Level Act   c342760966f4: P2 M Global Theory Lev Dict ht Level Act   c342760966f4
-- statement:
--   The P2 M Global Theory Lev Dict ht Level Act   c342760966f4 construction uses the P2 M Global Theory Lev Dict ht Level Act   c342760966f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsFullSetCompEquiv.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsFullSetCompEquiv.lean#L49-L51

import Mathlib
import Definitions.hex_3f.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCompletionAt
import Definitions.hex_7f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsFullSetCompEquiv
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField TensorProduct
open GlobalTheory GlobalTheory.LevDict
open GlobalTheory.UPel.HT GlobalTheory.DrinLev.HT
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ} {S : Scheme.{0}}
  {s : S ⟶ Sp R}

theorem P2M_GlobalTheory_LevDict_htLevelAct___c342760966f4 {o : Obj b N s} {w : Ideal (𝓞 D.F)} {m : ℕ} {e : D.O} (L : HTLevel o w m e)
    (g : GL (Fin D.n) (𝓞 D.F ⧸ w ^ m)) (x : Fin D.n → 𝓞 D.F ⧸ w ^ m) :
    (htLevelAct L g).α x = L.α (g.val.mulVec x) := by sorry

alias «GlobalTheory».«LevDict».«htLevelAct_α» := P2M_GlobalTheory_LevDict_htLevelAct___c342760966f4

attribute [defeq] P2M_GlobalTheory_LevDict_htLevelAct___c342760966f4
