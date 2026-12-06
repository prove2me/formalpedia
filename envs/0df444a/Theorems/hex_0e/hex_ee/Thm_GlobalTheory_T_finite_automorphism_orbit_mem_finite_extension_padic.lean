-- Prove2me | Theorems.hex_0e.hex_ee.Thm_GlobalTheory_T_finite_automorphism_orbit_mem_finite_extension_padic
-- name    : GlobalTheory.T.finite_automorphism_orbit_mem_finite_extension_padic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:08:59.765827+00:00
-- url     : https://prove2.me/theorems/0eeeacac-184b-56af-a0ae-9456a98f9db1
-- title:
--   T: finite automorphism orbit mem finite extension padic
-- statement:
--   The T construction uses the finite automorphism orbit mem finite extension padic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteAutomorphismOrbitMemFiniteExtensionPadicStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteAutomorphismOrbitMemFiniteExtensionPadicStatement.lean#L9-L10

import Mathlib
import Definitions.hex_1c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAutomorphismOrbitMemFiniteExtensionPadic
import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAutomorphismOrbitMemFiniteExtensionPadicStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.ConjugateSelfDual GlobalTheory.Cong
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_automorphism_orbit_mem_finite_extension_padic : ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (J : Type) (z : J → ℂ), (Set.range fun σ : ℂ ≃+* ℂ => fun j => σ (z j)).Finite → ∃ L : IntermediateField ℚ_[l] (Qbar l), FiniteDimensional ℚ_[l] L ∧ ∀ j, ι.symm (z j) ∈ L := by sorry
