-- Prove2me | Theorems.hex_1b.hex_a5.Thm_GlobalTheory_HilbertThetaSeries_RatSlash_rhom_apply
-- name    : GlobalTheory.HilbertThetaSeries.RatSlash.rhom_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T14:30:58.981011+00:00
-- url     : https://prove2.me/theorems/1ba53ced-1705-5854-9319-cca35dd493b2
-- title:
--   Rat Slash: rhom apply
-- statement:
--   The Rat Slash construction uses the rhom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/HilbertSlashRationalMatrixProperties.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/HilbertSlashRationalMatrixProperties.lean#L76-L79

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_47.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashRationalMatrixProperties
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
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.RatSlash
variable {F : Type} [Field F] [NumberField F]
variable [IsTotallyReal F]

theorem GlobalTheory.HilbertThetaSeries.RatSlash.rhom_apply (v : InfinitePlace F) (x : F) : rhom x v = reAt v x := by sorry
