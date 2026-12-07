-- Prove2me | Theorems.hex_17.hex_82.Thm_GlobalTheory_PMC_Bridge_phiVB_eq
-- name    : GlobalTheory.PMC.Bridge.phiVB_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:53:18.226402+00:00
-- url     : https://prove2.me/theorems/1782acb6-8905-58ce-b051-cd0667abde08
-- title:
--   Bridge: phi VB eq
-- statement:
--   The Bridge construction uses the phi VB eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LubinTateCrystallineOfLocal.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LubinTateCrystallineOfLocal.lean#L15-L19

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_fe.hex_e6.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_LTCrys
import Definitions.hex_25.hex_41.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_EqNegOneOfJumpAt
import Definitions.hex_0d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapAlgebraMap
import Definitions.hex_f4.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FKEqResDeg
import Definitions.hex_97.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LubinTateCrystallineOfLocal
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.LocLanglands GlobalTheory.WeilDeligne TensorProduct CompanionTheory.PRW.ACWD GlobalTheory.PZ GlobalTheory.PMC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.PMC GlobalTheory.PMC.Bridge

theorem GlobalTheory.PMC.Bridge.phiVB_eq {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K LL : FinExt l) :
    phiVB P (LL := ↥LL.1) (V := Fin 1 → ↥LL.1) = φVB (P.PD K) (LL := ↥LL.1) (V := Fin 1 → ↥LL.1) := by sorry
