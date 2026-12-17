-- Prove2me | Theorems.hex_1f.hex_6d.Thm_P2M_GlobalTheory_T_exists_global_scalar_prime_to_conj_polarisationLattice__ecd9ab8ed840
-- name    : P2M_GlobalTheory_T_exists_global_scalar_prime_to_conj_polarisationLattice__ecd9ab8ed840
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:32:15.874894+00:00
-- url     : https://prove2.me/theorems/1f6d095d-0b26-5ef5-a262-c2db614b8494
-- title:
--   P2 M Global Theory T exists global scalar prime to conj polarisation Lattice  ecd9ab8ed840: P2 M Global Theory T exists global scalar prime to conj polarisation Lattice  ecd9ab8ed840
-- statement:
--   The P2 M Global Theory T exists global scalar prime to conj polarisation Lattice  ecd9ab8ed840 construction uses the P2 M Global Theory T exists global scalar prime to conj polarisation Lattice  ecd9ab8ed840 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGlobalScalarPrimeToConjPolarisationLatticeStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGlobalScalarPrimeToConjPolarisationLatticeStatement.lean#L14-L15

import Mathlib
import Definitions.hex_b3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlobalScalarPrimeToConjPolarisationLattice
import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
import Definitions.hex_a0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlobalScalarPrimeToConjPolarisationLatticeStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftLevel
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_global_scalar_prime_to_conj_polarisationLattice__ecd9ab8ed840 : ∀ (D : D7) (n : ℕ) (Λ ΛT : Lt D.host.E n), IsAA Λ ΛT → ∀ P : Finset (Formalism.L2.DIV.Pl D.host.E), ∃ γ : D.host.E, γ ≠ 0 ∧ ∃ s : 𝓞 D.host.E, (∀ PP ∈ P, s ∉ conjI PP.asIdeal) ∧ (∀ v ∈ Λ, ((s : D.host.E) * γ⁻¹) • v ∈ ΛT) ∧ (∀ v ∈ ΛT, ((s : D.host.E) * γ) • v ∈ Λ) := by sorry

alias «GlobalTheory».«T».«exists_global_scalar_prime_to_conj_polarisationLattice'» := P2M_GlobalTheory_T_exists_global_scalar_prime_to_conj_polarisationLattice__ecd9ab8ed840
