-- Prove2me | Theorems.hex_16.hex_de.Thm_GlobalTheory_LevelHecke_locExt_red
-- name    : GlobalTheory.LevelHecke.locExt_red
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:48:03.936498+00:00
-- url     : https://prove2.me/theorems/16de1087-ed10-5902-b0e5-e34bb44b055f
-- title:
--   Level Hecke: loc Ext red
-- statement:
--   The Level Hecke construction uses the loc Ext red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GlESymmApply.lean#L119-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GlESymmApply.lean#L119-L142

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

theorem GlobalTheory.LevelHecke.locExt_red (res : R →+* k) (t : R) (hu : Unram res t) (M : Submodule R V) (pr : M →+ W)
    (hs : ∀ (a : R) z, pr (a • z) = res a • pr z) (hsurj : Function.Surjective pr)
    (hker : ∀ z, pr z = 0 ↔ z.1 ∈ RingHom.ker res • M) : Red res t (loc res M) (locExt res M pr) := by sorry
