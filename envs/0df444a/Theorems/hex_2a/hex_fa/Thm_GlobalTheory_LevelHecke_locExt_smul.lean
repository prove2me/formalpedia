-- Prove2me | Theorems.hex_2a.hex_fa.Thm_GlobalTheory_LevelHecke_locExt_smul
-- name    : GlobalTheory.LevelHecke.locExt_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:46:29.710359+00:00
-- url     : https://prove2.me/theorems/2afa2a0c-26e5-5d43-bd62-9e952025a664
-- title:
--   Level Hecke: loc Ext smul
-- statement:
--   The Level Hecke construction uses the loc Ext smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GlESymmApply.lean#L109-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GlESymmApply.lean#L109-L117

import Mathlib
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix Classical
open scoped TensorProduct
variable {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]
variable {W : Type} [AddCommGroup W] [Module k W]

theorem GlobalTheory.LevelHecke.locExt_smul (res : R →+* k) (M : Submodule R V) (pr : M →+ W) (hs : ∀ (a : R) z, pr (a • z) = res a • pr z)
    (a : R) (x : V) (hx : x ∈ loc res M) : locExt res M pr (a • x) = res a • locExt res M pr x := by sorry
