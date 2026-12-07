-- Prove2me | solution 1 for GlobalTheory.FrobRoots.coeff_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:00:55.604005+00:00
-- url     : https://prove2.me/submissions/a9a41767-d590-4585-adcd-a68f4a6cfc41

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_07.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfTiltCompatibleSequence
import Theorems.hex_ab.hex_0c.Thm_GlobalTheory_LTTilt_coeff_eq_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.FrobRoots
open Ideal
namespace GlobalTheory.FrobRoots
theorem _root_.solution {O : Type} [CommRing O] {l : ℕ} [Fact l.Prime] [Fact (¬ IsUnit (l : O))]
    (z : PreTilt O l) (m : ℕ) : PreTilt.coeff m (z ^ (l ^ m)) = PreTilt.coeff 0 z := by
  rw [map_pow, GlobalTheory.LTTilt.coeff_eq_pow z 0 m, zero_add]
end GlobalTheory.FrobRoots
