-- Prove2me | Theorems.hex_05.hex_2e.Thm_GlobalTheory_FrameRead_LiftEquiv_rowAct_detPol_eq
-- name    : GlobalTheory.FrameRead.LiftEquiv.rowAct_detPol_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:35:38.784222+00:00
-- url     : https://prove2.me/theorems/052ebf23-9d8b-5efb-a1c4-991b1f044940
-- title:
--   Lift Equiv: row Act det Pol eq
-- statement:
--   The Lift Equiv construction uses the row Act det Pol eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylTensorLiftEquivariant.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylTensorLiftEquivariant.lean#L28-L34

import Mathlib
import Definitions.hex_1d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamGApply
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_bc.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylTensorLiftEquivariant
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.GradedWeylDivisibility MvPolynomial
open GlobalTheory.FrameRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameRead GlobalTheory.FrameRead.LiftEquiv

theorem GlobalTheory.FrameRead.LiftEquiv.rowAct_detPol_eq {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    rowAct R M (detPol R n) = MvPolynomial.C M.det * detPol R n := by sorry
