-- Prove2me | Theorems.hex_1e.hex_c1.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsAbove_smul_apply_of_eq
-- name    : GroundTheory.Global.IdeleGroup.finiteUnitsAbove_smul_apply_of_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:47:44.106865+00:00
-- url     : https://prove2.me/theorems/1ec1337e-e0e5-4924-968e-56726dc1d41b
-- title:
--   Idele Group: finite Units Above smul apply of eq
-- statement:
--   The Idele Group construction uses the finite Units Above smul apply of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleHerbrand/Places.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleHerbrand/Places.lean#L30-L36

import Mathlib
import Definitions.hex_2b.hex_0b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand_Product
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Definitions.hex_73.hex_a8.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrandInfinite
import Definitions.hex_a2.hex_98.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand_Places
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GroundTheory.GroupCoh
  AdeleBaseChange SemiLocal
open scoped Pointwise NumberField.LiesOver
noncomputable section
open GroundTheory.Global.IdeleGroup
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (v : HeightOneSpectrum (𝓞 K))

theorem GroundTheory.Global.IdeleGroup.finiteUnitsAbove_smul_apply_of_eq (σ : Gal(L/K))
    (y : (w : PlacesOver L v) → (w.1.adicCompletion L)ˣ) (w w' : PlacesOver L v)
    (h : w' = σ • w) :
    (((σ • y) w' : (w'.1.adicCompletion L)ˣ) : w'.1.adicCompletion L) =
      galEquiv v σ w.1 w'.1 (by rw [h]; rfl) (y w) := by sorry
