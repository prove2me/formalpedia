-- Prove2me | Theorems.hex_31.hex_04.Thm_P2M_GlobalTheory_KJInf_ValPol_natW_anti__cfd91a6f005e
-- name    : P2M_GlobalTheory_KJInf_ValPol_natW_anti__cfd91a6f005e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:27:05.051321+00:00
-- url     : https://prove2.me/theorems/3104d60e-abaa-5e21-8bfd-0d4aea125467
-- title:
--   P2 M Global Theory KJInf Val Pol nat W anti  cfd91a6f005e: P2 M Global Theory KJInf Val Pol nat W anti  cfd91a6f005e
-- statement:
--   The P2 M Global Theory KJInf Val Pol nat W anti  cfd91a6f005e construction uses the P2 M Global Theory KJInf Val Pol nat W anti  cfd91a6f005e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FrameValuesPolynomialDetStableHomogeneous.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FrameValuesPolynomialDetStableHomogeneous.lean#L109-L110

import Mathlib
import Definitions.hex_a4.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StabOrd
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeylDeterminantTwistTensorFiniteDimensionalStablStatement
import Definitions.hex_e5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameValuesPolynomialDetStableHomogeneous
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.KJInf GlobalTheory.KJInf.ValPol
variable {ι : Type} [Fintype ι] {a : ℕ}

theorem P2M_GlobalTheory_KJInf_ValPol_natW_anti__cfd91a6f005e (l : DomWeight a) : Antitone l.natW := by sorry

alias «GlobalTheory».«KJInf».«ValPol».«natW_anti'» := P2M_GlobalTheory_KJInf_ValPol_natW_anti__cfd91a6f005e
