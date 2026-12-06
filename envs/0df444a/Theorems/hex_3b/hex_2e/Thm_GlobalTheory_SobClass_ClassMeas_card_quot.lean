-- Prove2me | Theorems.hex_3b.hex_2e.Thm_GlobalTheory_SobClass_ClassMeas_card_quot
-- name    : GlobalTheory.SobClass.ClassMeas.card_quot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:12:50.811889+00:00
-- url     : https://prove2.me/theorems/3b2e65aa-92a9-5393-ad8d-8bddcda6f0a8
-- title:
--   Class Meas: card quot
-- statement:
--   The Class Meas construction uses the card quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurablePeriodicArchRestriction.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurablePeriodicArchRestriction.lean#L101-L104

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_6e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSlice
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurablePeriodicArchRestriction
import Theorems.hex_87.hex_24.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_quot
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_99.hex_f7.Thm_ReciprocityTheory_Aut_SplitPlace_card_quot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SobClass GlobalTheory.SobClass.ClassMeas
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.SobClass.ClassMeas.card_quot (m : ℕ) : Nat.card (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)}) = m ^ Module.finrank ℤ (𝓞 F) := by sorry
