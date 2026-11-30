-- Prove2me | Theorems.hex_42.hex_fe.Thm_GlobalTheory_CuspRep_det_map
-- name    : GlobalTheory.CuspRep.det_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:14:58.019088+00:00
-- url     : https://prove2.me/theorems/42fedef9-838e-4521-8ae9-fb6764d852f7
-- title:
--   Cusp Rep: det map
-- statement:
--   The Cusp Rep construction uses the det map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DifferentiableAtChart.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DifferentiableAtChart.lean#L53-L55

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_92.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwConj
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfValuedEq
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open scoped ContDiff
open GlobalTheory GlobalTheory.CuspRep
variable {R S T : Type}
variable [CommRing R] [CommRing S] [CommRing T] {a : ℕ}

theorem GlobalTheory.CuspRep.det_map (p : S →+* T) (g : GL (Fin a) S) :
    ((GeneralLinearGroup.det (GeneralLinearGroup.map p g) : Tˣ) : T) = p (GeneralLinearGroup.det g : Sˣ) := by sorry
