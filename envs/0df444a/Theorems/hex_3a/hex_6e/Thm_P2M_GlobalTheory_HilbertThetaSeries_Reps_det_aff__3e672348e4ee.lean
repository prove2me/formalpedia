-- Prove2me | Theorems.hex_3a.hex_6e.Thm_P2M_GlobalTheory_HilbertThetaSeries_Reps_det_aff__3e672348e4ee
-- name    : P2M_GlobalTheory_HilbertThetaSeries_Reps_det_aff__3e672348e4ee
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:34:57.108458+00:00
-- url     : https://prove2.me/theorems/3a6ec8c8-3dac-5b28-b3d3-770830f85fbd
-- title:
--   P2 M Global Theory Hilbert Theta Series Reps det aff  3e672348e4ee: P2 M Global Theory Hilbert Theta Series Reps det aff  3e672348e4ee
-- statement:
--   The P2 M Global Theory Hilbert Theta Series Reps det aff  3e672348e4ee construction uses the P2 M Global Theory Hilbert Theta Series Reps det aff  3e672348e4ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/Gl2AdelicDoubleCosetDecompositionTotallyReal.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/Gl2AdelicDoubleCosetDecompositionTotallyReal.lean#L23-L25

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_62.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_MaximalCompactGL2FiniteAdeleCharacterization
import Definitions.hex_e1.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_FiniteNarrowIdeleClassesAndUnitsModSquares
import Definitions.hex_b0.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsDifferentGeneratorTotallyPositiveTranslate
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_3d.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_Gl2AdelicDoubleCosetDecompositionTotallyReal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.Reps
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_HilbertThetaSeries_Reps_det_aff__3e672348e4ee {R : Type} [CommRing R] (y : Rˣ) (x : R) : Matrix.GeneralLinearGroup.det (aff y x) = y := by sorry

alias «GlobalTheory».«HilbertThetaSeries».«Reps».«det_aff'» := P2M_GlobalTheory_HilbertThetaSeries_Reps_det_aff__3e672348e4ee
