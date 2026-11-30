-- Prove2me | Theorems.hex_24.hex_81.Thm_GlobalTheory_PD_span_omB_comap_finite_projective
-- name    : GlobalTheory.PD.span_omB_comap_finite_projective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:58:01.472883+00:00
-- url     : https://prove2.me/theorems/248183ea-30a7-5e68-9316-d598e6b4facc
-- title:
--   PD: span om B comap finite projective
-- statement:
--   The PD construction uses the span om B comap finite projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRegularFormsFiniteProjectiveSmooth.lean#L17-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRegularFormsFiniteProjectiveSmooth.lean#L17-L57

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_20.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraEqRangeExteriorPowerStatement
import Definitions.hex_bc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraClosurePropertiesStatement
import Definitions.hex_99.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRegularFormsFiniteProjectiveSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.PD

theorem GlobalTheory.PD.span_omB_comap_finite_projective : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (B : Subalgebra k K) [IsFractionRing B K] [Algebra.Smooth k B] (p : ℕ) (W : Type) [AddCommGroup W] [Module K W] [Module k W] [IsScalarTower k K W] (e : W →ₗ[K] DR k K), Function.Injective e → LinearMap.range e = ⋀[K]^p Ω[K⁄k] → Module.Finite B (Submodule.span B ((omB k K B p).comap (e.restrictScalars k) : Set W)) ∧ Module.Projective B (Submodule.span B ((omB k K B p).comap (e.restrictScalars k) : Set W)) := by sorry
