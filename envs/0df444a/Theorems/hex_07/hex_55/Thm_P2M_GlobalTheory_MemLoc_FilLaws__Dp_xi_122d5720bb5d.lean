-- Prove2me | Theorems.hex_07.hex_55.Thm_P2M_GlobalTheory_MemLoc_FilLaws__Dp_xi_122d5720bb5d
-- name    : P2M_GlobalTheory_MemLoc_FilLaws__Dp_xi_122d5720bb5d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:33:24.521002+00:00
-- url     : https://prove2.me/theorems/0755d6f2-a92c-5490-b4df-09b2c2282c6a
-- title:
--   P2 M Global Theory Mem Loc Fil Laws  Dp xi 122d5720bb5d: P2 M Global Theory Mem Loc Fil Laws  Dp xi 122d5720bb5d
-- statement:
--   The P2 M Global Theory Mem Loc Fil Laws  Dp xi 122d5720bb5d construction uses the P2 M Global Theory Mem Loc Fil Laws  Dp xi 122d5720bb5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRFiltrationLaws.lean#L76-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRFiltrationLaws.lean#L76-L92

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_b9.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompatibleRootsOfUnityAndTiltPadicStatement
import Definitions.hex_ff.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerThetaLocalizedEqSpanFontaineXiElementStatement
import Definitions.hex_53.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPowStatement
import Definitions.hex_19.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsFieldStatement
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemDeRhamFiltrationIffXiPowStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRFiltrationLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.FilLaws
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_MemLoc_FilLaws__Dp_xi_122d5720bb5d (e : Per.Fl l) (he : IsEps e) (g : Per.Gq l) :
    ∃ c d : Per.BdRp l, Per.σDp g (aDp l (xi e)) = aDp l (xi e) * c ∧ c * d = 1 := by sorry

alias «GlobalTheory».«MemLoc».«FilLaws».«σDp_xi» := P2M_GlobalTheory_MemLoc_FilLaws__Dp_xi_122d5720bb5d
