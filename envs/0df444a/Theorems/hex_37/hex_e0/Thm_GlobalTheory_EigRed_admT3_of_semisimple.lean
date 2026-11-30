-- Prove2me | Theorems.hex_37.hex_e0.Thm_GlobalTheory_EigRed_admT3_of_semisimple
-- name    : GlobalTheory.EigRed.admT3_of_semisimple
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:03:27.985001+00:00
-- url     : https://prove2.me/theorems/37e082b0-9aa5-5cc3-83a8-2785b3fea118
-- title:
--   Eig Red: adm T3 of semisimple
-- statement:
--   The Eig Red construction uses the adm T3 of semisimple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdempotentImageStableOfEquivariant.lean#L83-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdempotentImageStableOfEquivariant.lean#L83-L117

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_87.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentImageStableOfEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.EigRed
open Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)

theorem GlobalTheory.EigRed.admT3_of_semisimple : ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (Y : NExp D.R D.host D.what₂ D.LL0 N X) (E : Formalism.MainNotions.IntegralHeckeForms.ExpDat Y), Formalism.MainNotions.IntegralHeckeForms.IsotypicPartsInternalDirectSum Y E → Formalism.MainNotions.IntegralHeckeForms.GroupAlgebraIntegrality Y → Y.sig_all → (∀ i j b, X.NonzeroIndexPlace i → ⨆ ev, Formalism.MainNotions.IntegralHeckeForms.Eigsp Y i j b ev = ⊤) → Formalism.MainNotions.IntegralHeckeForms.GoodLatticePoints Y := by sorry
