-- Prove2me | Theorems.hex_15.hex_89.Thm_Formalism_IndefR_Fin_conj_of_cA
-- name    : Formalism.IndefR.Fin.conj_of_cA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:18:24.479314+00:00
-- url     : https://prove2.me/theorems/158985aa-2c68-557e-ae60-dd3d6d24476b
-- title:
--   Fin: conj of c A
-- statement:
--   The Fin construction uses the conj of c A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemUniq.lean#L171-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemUniq.lean#L171-L192

import Definitions.hex_d4.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSum
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fin.conj_of_cA {P Q : HeightOneSpectrum (𝓞 D.host.E)} {e e' : AE D} (he : Formalism.L2.NTheta.IsIdemAt e P)
    (he' : Formalism.L2.NTheta.IsIdemAt e' Q) (hc : e' = cA D e) : Lev.IsConjPl (D := D) P Q := by sorry
