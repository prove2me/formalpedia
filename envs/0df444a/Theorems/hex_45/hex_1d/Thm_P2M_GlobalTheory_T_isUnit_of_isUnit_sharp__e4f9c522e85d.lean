-- Prove2me | Theorems.hex_45.hex_1d.Thm_P2M_GlobalTheory_T_isUnit_of_isUnit_sharp__e4f9c522e85d
-- name    : P2M_GlobalTheory_T_isUnit_of_isUnit_sharp__e4f9c522e85d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:02:59.018584+00:00
-- url     : https://prove2.me/theorems/451dc3cc-1376-4045-9e93-ccbf7a1574a3
-- title:
--   P2 M Global Theory T is Unit of is Unit sharp  e4f9c522e85d: P2 M Global Theory T is Unit of is Unit sharp  e4f9c522e85d
-- statement:
--   The P2 M Global Theory T is Unit of is Unit sharp  e4f9c522e85d construction uses the P2 M Global Theory T is Unit of is Unit sharp  e4f9c522e85d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsUnitOfIsUnitSharpStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsUnitOfIsUnitSharpStatement.lean#L8-L9

import Mathlib
import Definitions.hex_bc.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOfIsUnitSharp
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_ed.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOfIsUnitSharpStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isUnit_of_isUnit_sharp__e4f9c522e85d : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (a : A.A), IsUnit (A.sharp a) → IsUnit a := by sorry

alias «GlobalTheory».«T».«isUnit_of_isUnit_sharp'» := P2M_GlobalTheory_T_isUnit_of_isUnit_sharp__e4f9c522e85d
