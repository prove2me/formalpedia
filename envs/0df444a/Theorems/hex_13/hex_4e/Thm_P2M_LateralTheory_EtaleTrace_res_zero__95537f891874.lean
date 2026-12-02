-- Prove2me | Theorems.hex_13.hex_4e.Thm_P2M_LateralTheory_EtaleTrace_res_zero__95537f891874
-- name    : P2M_LateralTheory_EtaleTrace_res_zero__95537f891874
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:40:08.86496+00:00
-- url     : https://prove2.me/theorems/134e3561-8dc9-59f6-b29f-9411bdaa18a0
-- title:
--   P2 M Lateral Theory Etale Trace res zero  95537f891874: P2 M Lateral Theory Etale Trace res zero  95537f891874
-- statement:
--   The P2 M Lateral Theory Etale Trace res zero  95537f891874 construction uses the P2 M Lateral Theory Etale Trace res zero  95537f891874 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/EtaleTateTwistSectionConstantOnPointsOfConnected.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/EtaleTateTwistSectionConstantOnPointsOfConnected.lean#L31-L31

import Definitions.hex_a6.hex_f4.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionsDeterminedByPointsOfProper
import Definitions.hex_cd.hex_50.Def_Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic
import Definitions.hex_d3.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsGlueOfForgetIsSheaf
import Definitions.hex_40.hex_56.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionConstantOnPointsOfConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace

theorem P2M_LateralTheory_EtaleTrace_res_zero__95537f891874 {q : ℕ} {V U : Scheme.{0}} (g : V ⟶ U) : Sec.res g (0 : Sec (tw q 0) U) = 0 := by sorry

alias «LateralTheory».«EtaleTrace».«res_zero'» := P2M_LateralTheory_EtaleTrace_res_zero__95537f891874
