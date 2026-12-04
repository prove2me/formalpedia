-- Prove2me | Theorems.hex_3f.hex_bb.Thm_GlobalTheory_PendOf_Model_mk_of
-- name    : GlobalTheory.PendOf.Model.mk_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:16:35.799841+00:00
-- url     : https://prove2.me/theorems/3fbbec80-7b9f-5399-b2ea-68bd85a4d8ea
-- title:
--   Model: mk of
-- statement:
--   The Model construction uses the mk of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsOpenSubgroup.lean#L427-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsOpenSubgroup.lean#L427-L436

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_38.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsLabOfOrder
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LabelSettingTameGenerator
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a4.hex_60.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOpenSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.Model
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Polynomial Module GlobalTheory.WeilDeligne Formalism.CyclotomicNorms
open TensorProduct
variable {D : D7}

theorem GlobalTheory.PendOf.Model.mk_of (P : PairedCharacterCondition.Pend D) : GlobalTheory.PendOf.mk P.lz P.eSer_eq P.eSer_LL P.zetaPrimitiveRoot (omOf P) P.inertiaCharpoly_eigenvalues P.inertiaCharpoly_character (cenOf P)
    P.zL_stable P.prMt_type P.Par_surj = P := by sorry
