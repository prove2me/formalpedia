-- Prove2me | Theorems.hex_1f.hex_d1.Thm_P2M_UpperTheory_TNZ_Grp_Uniformizer__algebraMap_ne_zero_d59da8c0bffd
-- name    : P2M_UpperTheory_TNZ_Grp_Uniformizer__algebraMap_ne_zero_d59da8c0bffd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:20:42.940415+00:00
-- url     : https://prove2.me/theorems/1fd12c2a-c2d3-5e97-8979-87ae71eaa0f9
-- title:
--   P2 M Upper Theory TNZ Grp Uniformizer  algebra Map ne zero d59da8c0bffd: P2 M Upper Theory TNZ Grp Uniformizer  algebra Map ne zero d59da8c0bffd
-- statement:
--   The P2 M Upper Theory TNZ Grp Uniformizer  algebra Map ne zero d59da8c0bffd construction uses the P2 M Upper Theory TNZ Grp Uniformizer  algebra Map ne zero d59da8c0bffd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Uniformizer₂.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Uniformizer₂.lean#L13-L16

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_74.hex_70.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Uniformizer__b26d8868feb98403
import Theorems.hex_cc.hex_58.Thm_Formalism_DivisionValues_SemilocalBasisHermitianTwistDivisors_algebraMap_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d7.hex_ee.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_algebraMap_ne_zero
import Theorems.hex_fd.hex_85.Thm_Formalism_L2_SG_Pf_OrthogonalComplementGenusMass_algebraMap_ne_zero
import Theorems.hex_a0.hex_69.Thm_GlobalTheory_LatBasisAt_algebraMap_ne_zero
import Theorems.hex_ba.hex_29.Thm_ReciprocityTheory_PGsh_L2_SecondCohomologyLattice_algebraMap_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.Uniformizer₂

theorem P2M_UpperTheory_TNZ_Grp_Uniformizer__algebraMap_ne_zero_d59da8c0bffd {w : 𝒪[k]} (hw : w ≠ 0) : algebraMap 𝒪[k] k w ≠ 0 := by sorry

alias «UpperTheory».«TNZ».«Grp».«Uniformizer₂».«algebraMap_ne_zero» := P2M_UpperTheory_TNZ_Grp_Uniformizer__algebraMap_ne_zero_d59da8c0bffd
