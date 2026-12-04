-- Prove2me | solution 1 for GlobalTheory.HatNF.GenPlus.star_GGi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:00:25.286495+00:00
-- url     : https://prove2.me/submissions/85c8a3b4-b082-4da7-93c1-e6b0ad09b2a6

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_cc.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlusHatsPassGenerators
import Theorems.hex_9d.hex_60.Thm_GlobalTheory_HatNF_GenPlus_star_inv_eq
import Theorems.hex_6b.hex_cf.Thm_GlobalTheory_HatNF_GenPlus_star_GG
import Theorems.hex_41.hex_ec.Thm_Formalism_FourierDecayAlt_P_Fr3_star_GG
import Theorems.hex_43.hex_15.Thm_Formalism_FourierDecayAlt_P_Fr5_star_GG
import Theorems.hex_1d.hex_ef.Thm_Formalism_FourierDecayAlt_P_Fr8_star_GG
import Theorems.hex_e3.hex_ec.Thm_Formalism_FourierDecayAlt_P_Fr9_star_GG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.GenPlus
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {P : M.Par} {d : Q.NFData P A}
variable [StarModule ℂ A]
namespace GlobalTheory.HatNF.GenPlus
theorem _root_.solution (h : HatHyp d) : star d.L.GGi = d.L.GGi := star_inv_eq (star_GG h) d.L.GG_GGi d.L.GG_GGi
end GlobalTheory.HatNF.GenPlus
