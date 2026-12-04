-- Prove2me | Theorems.hex_0e.hex_7f.Thm_Formalism_IndefR_Fock_Skew_heis_mul_conj
-- name    : Formalism.IndefR.Fock.Skew.heis_mul_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:15:34.293121+00:00
-- url     : https://prove2.me/theorems/0e7fe7d8-862f-55ba-85eb-3ba23112011b
-- title:
--   Skew: heis mul conj
-- statement:
--   The Skew construction uses the heis mul conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IntegralTranslate.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IntegralTranslate.lean#L69-L76

import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_e1.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IntegralTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Skew
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fock.Skew.heis_mul_conj {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {S T : HSp D} (f g : WO S T → ℂ)
    (v w : WO S T) :
    heisO ψ S T v f w * starRingEnd ℂ (heisO ψ S T v g w) = f (w + v) * starRingEnd ℂ (g (w + v)) := by sorry
