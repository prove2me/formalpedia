-- Prove2me | Theorems.hex_35.hex_ff.Thm_P2M_GlobalTheory_Cyc_InvKilled_act_algebraMap__e7e91aae00a6
-- name    : P2M_GlobalTheory_Cyc_InvKilled_act_algebraMap__e7e91aae00a6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:02:39.726414+00:00
-- url     : https://prove2.me/theorems/35ff2ad5-b6b2-5a76-9d57-1d8be3c08f63
-- title:
--   P2 M Global Theory Cyc Inv Killed act algebra Map  e7e91aae00a6: P2 M Global Theory Cyc Inv Killed act algebra Map  e7e91aae00a6
-- statement:
--   The P2 M Global Theory Cyc Inv Killed act algebra Map  e7e91aae00a6 construction uses the P2 M Global Theory Cyc Inv Killed act algebra Map  e7e91aae00a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantsVanishAtPrimeOfAdmissible.lean#L149-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantsVanishAtPrimeOfAdmissible.lean#L149-L154

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_42.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTauComponentFrameOfLatticeStatement
import Definitions.hex_d1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulMemOfTwistedInvariantModLatticeStatement
import Definitions.hex_7b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegralStatement
import Definitions.hex_53.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulMemOL
import Definitions.hex_cc.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsVanishAtPrimeOfAdmissible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.InvKilled
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_Cyc_InvKilled_act_algebraMap__e7e91aae00a6 {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} (ha : IsActC act)
    (g : GQ l) (x : ℚ_[l]) :
    act g (algebraMap ℚ_[l] (PadicComplex l) x) = algebraMap ℚ_[l] (PadicComplex l) x := by sorry

alias «GlobalTheory».«Cyc».«InvKilled».«act_algebraMap'» := P2M_GlobalTheory_Cyc_InvKilled_act_algebraMap__e7e91aae00a6
