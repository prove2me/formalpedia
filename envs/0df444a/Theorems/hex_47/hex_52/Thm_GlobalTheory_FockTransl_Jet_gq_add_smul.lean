-- Prove2me | Theorems.hex_47.hex_52.Thm_GlobalTheory_FockTransl_Jet_gq_add_smul
-- name    : GlobalTheory.FockTransl.Jet.gq_add_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T06:28:35.825981+00:00
-- url     : https://prove2.me/theorems/4752a42e-1859-58ce-9ef9-90040a545904
-- title:
--   Jet: gq add smul
-- statement:
--   The Jet construction uses the gq add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockCreationOperatorReading.lean#L51-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockCreationOperatorReading.lean#L51-L60

import Mathlib
import Definitions.hex_2a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamF
import Definitions.hex_59.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumReImAddSmul
import Definitions.hex_0a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationOperatorReading
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
noncomputable section
open GlobalTheory GlobalTheory.FockTransl GlobalTheory.FockTransl.Jet
open Complex
variable {D : D7}

theorem GlobalTheory.FockTransl.Jet.gq_add_smul {ι : Type} [Fintype ι] {a b : ℕ} (c : ι → ℝ) (z e : VCx ι a b) (t : ℝ) :
    gq c (z + t • e) = gq c z + t * gD c z e + t ^ 2 * gq c e := by sorry
