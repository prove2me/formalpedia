-- Prove2me | Theorems.hex_2d.hex_3d.Thm_DiscreteGroups_sglob_DzType_isTotallyComplex_of_algebra
-- name    : DiscreteGroups.sglob.DzType.isTotallyComplex_of_algebra
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:09:52.499343+00:00
-- url     : https://prove2.me/theorems/2d3d5740-52d0-54ed-b514-5bc2f3c790f1
-- title:
--   Dz Type: is Totally Complex of algebra
-- statement:
--   The Dz Type construction uses the is Totally Complex of algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalUnr.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalUnr.lean#L13-L15

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_cb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockValAe
import Definitions.hex_28.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIneEq
import Definitions.hex_10.hex_75.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalUnr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open scoped Pointwise
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType

theorem DiscreteGroups.sglob.DzType.isTotallyComplex_of_algebra {E L : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Field L]
    [NumberField L] [Algebra E L] : IsTotallyComplex L := by sorry
