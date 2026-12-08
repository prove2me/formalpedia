-- Prove2me | Theorems.hex_15.hex_52.Thm_GlobalTheory_T_exists_lattice_stabilizer_conj_finiteAdeleGL_integral
-- name    : GlobalTheory.T.exists_lattice_stabilizer_conj_finiteAdeleGL_integral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T20:59:28.039803+00:00
-- url     : https://prove2.me/theorems/1552efbf-5e98-5e21-af91-85d0c1cd2e35
-- title:
--   T: exists lattice stabilizer conj finite Adele GL integral
-- statement:
--   The T construction uses the exists lattice stabilizer conj finite Adele GL integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLatticeStabilizerConjFiniteAdeleGLIntegralStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLatticeStabilizerConjFiniteAdeleGLIntegralStatement.lean#L14-L15

import Mathlib
import Definitions.hex_b8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeStabilizerConjFiniteAdeleGLIntegral
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_c0.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_BorelGL
import Definitions.hex_73.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_LatticeIdealNonzero
import Definitions.hex_b4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeStabilizerConjFiniteAdeleGLIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_lattice_stabilizer_conj_finiteAdeleGL_integral : ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (s : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)), ∃ Λ : Submodule (𝓞 F) (Fin n → F), Submodule.IsLattice F Λ ∧ ∀ γ : GL (Fin n) F, (∀ y, (γ : Matrix (Fin n) (Fin n) F) *ᵥ y ∈ Λ ↔ y ∈ Λ) → s⁻¹ * PIW.ClassFinD.glIncl F n γ * s ∈ PIW.ClassFinD.KGL F n := by sorry
