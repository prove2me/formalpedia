-- Prove2me | Theorems.hex_21.hex_29.Thm_UpperTheory_BaseChangeIdentities_definiteN_of
-- name    : UpperTheory.BaseChangeIdentities.definiteN_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:13:09.125219+00:00
-- url     : https://prove2.me/theorems/2129711b-eff6-53c5-a96d-b5f09f64d21a
-- title:
--   Base Change Identities: definite N of
-- statement:
--   The Base Change Identities construction uses the definite N of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/Narrow.lean#L47-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/Narrow.lean#L47-L71

import Definitions.hex_c2.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_BaseChangeIsobaricNOf
import Definitions.hex_2b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivOfIsSubquotient
import Definitions.hex_2c.hex_f5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TwoAtCharZero
import Definitions.hex_97.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_Narrow
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs PositivityTheory.Rg.BcN
open UpperTheory UpperTheory.BaseChangeIdentities
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.BaseChangeBridge

theorem UpperTheory.BaseChangeIdentities.definiteN_of : BaseChangeIsobaricN → DefiniteN := by sorry
