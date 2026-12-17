-- Prove2me | Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeightParts_StepFromSlope_absorb
-- name    : GlobalTheory.HeightParts.StepFromSlope.absorb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:27:09.089429+00:00
-- url     : https://prove2.me/theorems/41e0164d-6e21-5aee-93db-aeee2485b640
-- title:
--   Step From Slope: absorb
-- statement:
--   The Step From Slope construction uses the absorb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieSlopePointIntegrality.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieSlopePointIntegrality.lean#L29-L39

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_bf.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSlopePointIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightParts GlobalTheory.HeightParts.StepFromSlope

theorem GlobalTheory.HeightParts.StepFromSlope.absorb {k C₁ C₀ l : ℝ} (hk : 0 ≤ k) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hl : Real.log 2 ≤ l) :
    k * C₁ * (l + Real.log (1 + C₀)) + C₀ ≤
      (k * C₁ * (1 + Real.log (1 + C₀) / Real.log 2) + C₀ / Real.log 2) * l := by sorry
