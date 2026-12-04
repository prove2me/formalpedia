-- Prove2me | Theorems.hex_44.hex_13.Thm_P2M_GlobalTheory_NL_WachMat_constantCoeff_rescale__06c23ba0ac7b
-- name    : P2M_GlobalTheory_NL_WachMat_constantCoeff_rescale__06c23ba0ac7b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:36:24.690483+00:00
-- url     : https://prove2.me/theorems/4413fa68-8c34-558d-8871-b58e4ab5ac04
-- title:
--   P2 M Global Theory NL Wach Mat constant Coeff rescale  06c23ba0ac7b: P2 M Global Theory NL Wach Mat constant Coeff rescale  06c23ba0ac7b
-- statement:
--   The P2 M Global Theory NL Wach Mat constant Coeff rescale  06c23ba0ac7b construction uses the P2 M Global Theory NL Wach Mat constant Coeff rescale  06c23ba0ac7b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MapConstantCoeffEqOne.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MapConstantCoeffEqOne.lean#L20-L21

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_c0.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionLawsOfRootsOfUnity
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapConstantCoeffEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WachMat
open PowerSeries
variable {L : Type} [Field L] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem P2M_GlobalTheory_NL_WachMat_constantCoeff_rescale__06c23ba0ac7b (u : L) (f : L⟦X⟧) : constantCoeff (rescale u f) = constantCoeff f := by sorry

alias «GlobalTheory».«NL».«WachMat».«constantCoeff_rescale'» := P2M_GlobalTheory_NL_WachMat_constantCoeff_rescale__06c23ba0ac7b
