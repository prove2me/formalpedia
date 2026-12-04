-- Prove2me | Theorems.hex_42.hex_d8.Thm_GlobalTheory_EtaJoin_semi_expand
-- name    : GlobalTheory.EtaJoin.semi_expand
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:36:56.162606+00:00
-- url     : https://prove2.me/theorems/42d8b941-485f-5c73-ad18-178907ee92a7
-- title:
--   Eta Join: semi expand
-- statement:
--   The Eta Join construction uses the semi expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConcreteProjectorEqOrthogonalProjection.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConcreteProjectorEqOrthogonalProjection.lean#L31-L39

import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_e6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcreteProjectorEqOrthogonalProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin Formalism.DivisionValues
noncomputable section
open GlobalTheory GlobalTheory.EtaJoin
variable {K : Type} [Field K] [StarRing K] {n d : ℕ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (σ : K →+* ℂ) (J : (Fin n → K) →ₛₗ[σ] W)

theorem GlobalTheory.EtaJoin.semi_expand (y : Fin n → K) : J y = ∑ i, σ (y i) • J (Pi.single i 1) := by sorry
