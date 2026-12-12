-- Prove2me | Theorems.hex_22.hex_7c.Thm_GlobalTheory_HilbertEis_nrm_pos
-- name    : GlobalTheory.HilbertEis.nrm_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:16:16.34211+00:00
-- url     : https://prove2.me/theorems/227cdf75-3a71-5763-9732-a81966d46e50
-- title:
--   Hilbert Eis: nrm pos
-- statement:
--   The Hilbert Eis construction uses the nrm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertEisensteinExpansionOfLipschitzHeckeZeta.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertEisensteinExpansionOfLipschitzHeckeZeta.lean#L41-L45

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_e8.hex_bb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TraceDualDifferent
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_97.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinSeriesLatticeDifferentiableOnStatement
import Definitions.hex_af.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumHilbertEisensteinConstantTermPartialZetaStatement
import Definitions.hex_9d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinNonconstantTermsHasSumStatement
import Definitions.hex_08.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GammaRealFunctionalEquationConstantEvenIntegerStatement
import Definitions.hex_ea.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinExpansionOfLipschitzHeckeZeta
import Theorems.hex_41.hex_08.Thm_GlobalTheory_EisPerB_nrm_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.LatVal GlobalTheory.LatJet
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.HilbertEis

theorem GlobalTheory.HilbertEis.nrm_pos {F : Type} [Field F] [NumberField F] (𝔞 : Frac F) : 0 < nrm 𝔞 := by sorry
