-- Prove2me | Theorems.hex_3e.hex_29.Thm_GlobalTheory_HilbertThetaSeries_GeneratorMatrix_val_wm
-- name    : GlobalTheory.HilbertThetaSeries.GeneratorMatrix.val_wm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T14:31:52.95389+00:00
-- url     : https://prove2.me/theorems/3e293bc2-98fe-59e3-aca7-69eb564bae21
-- title:
--   Generator Matrix: val wm
-- statement:
--   The Generator Matrix construction uses the val wm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/GenByTranslationsInversions.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/GenByTranslationsInversions.lean#L27-L28

import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_47.hex_15.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherMore
import Definitions.hex_ae.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_GenByTranslationsInversions
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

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
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.GeneratorMatrix
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HilbertThetaSeries.GeneratorMatrix.val_wm (c : Fˣ) : ((wm c : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![0, -(c : F)⁻¹; (c : F), 0] := by sorry
