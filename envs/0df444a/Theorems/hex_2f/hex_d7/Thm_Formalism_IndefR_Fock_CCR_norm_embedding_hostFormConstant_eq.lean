-- Prove2me | Theorems.hex_2f.hex_d7.Thm_Formalism_IndefR_Fock_CCR_norm_embedding_hostFormConstant_eq
-- name    : Formalism.IndefR.Fock.CCR.norm_embedding_hostFormConstant_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:45:03.564064+00:00
-- url     : https://prove2.me/theorems/2fd70141-13f0-5beb-a1d2-3e0c0b600bb0
-- title:
--   CCR: norm embedding host Form Constant eq
-- statement:
--   The CCR construction uses the norm embedding host Form Constant eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/RealPlaceImaginaryGeneratorReEqZero.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/RealPlaceImaginaryGeneratorReEqZero.lean#L20-L26

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.CCR
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fock.CCR.norm_embedding_hostFormConstant_eq (D : D7) (τ : D.what₂.Tau) : ‖tauE D τ D.host.xi0‖ = (tauE D τ D.host.xi0).im := by sorry
