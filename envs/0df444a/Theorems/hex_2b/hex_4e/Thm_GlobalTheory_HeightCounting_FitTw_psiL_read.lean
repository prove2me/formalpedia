-- Prove2me | Theorems.hex_2b.hex_4e.Thm_GlobalTheory_HeightCounting_FitTw_psiL_read
-- name    : GlobalTheory.HeightCounting.FitTw.psiL_read
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:47:25.51821+00:00
-- url     : https://prove2.me/theorems/2b4ede9a-7df5-54a2-b495-532d801e16e4
-- title:
--   Fit Tw: psi L read
-- statement:
--   The Fit Tw construction uses the psi L read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValSqNonsplit.lean#L164-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValSqNonsplit.lean#L164-L175

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_e2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedHeckeCharIdeleValueUniformiser
import Definitions.hex_18.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSqNonsplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FitTw
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain Neutral.B1

theorem GlobalTheory.HeightCounting.FitTw.psiL_read {D : D7} {χ : HChar D.host.E} (a : D.nd.Loc) (Q : Finset (PlE D.host)) (hQ : ∀ v, v ∉ Q → χ.UnrAt v)
    (h : IsGalOf D a Set.univ (D.ntw.psiL a) χ 0) :
    NC.ReadC D.nd.plOm.1 (D.ntw.psiL a) (NC.iotaC D a) (toHC χ) 0 := by sorry
