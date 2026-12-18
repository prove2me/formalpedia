-- Prove2me | Theorems.hex_10.hex_36.Thm_GlobalTheory_NeatUni_int_dvd_of_mem
-- name    : GlobalTheory.NeatUni.int_dvd_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T09:56:49.820476+00:00
-- url     : https://prove2.me/theorems/10360963-b4c3-5897-9218-7deba9229eed
-- title:
--   Neat Uni: int dvd of mem
-- statement:
--   The Neat Uni construction uses the int dvd of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsClassTrivialStabiliserAtTypePlace.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsClassTrivialStabiliserAtTypePlace.lean#L15-L22

import Mathlib
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_7b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRationalConjMemBoundedCompact
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_f0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsClassTrivialStabiliserAtTypePlace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_17.hex_fd.Thm_GlobalTheory_QuadraticZeta_int_dvd_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NeatUni
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain
open Formalism.AUTREP (GAf)
open scoped TensorProduct

theorem GlobalTheory.NeatUni.int_dvd_of_mem {R : Type} [CommRing R] {P : Ideal R} (hP : P ≠ ⊤) {p : ℕ} (hp : p.Prime) (h : (p : R) ∈ P)
    {z : ℤ} (hz : (z : R) ∈ P) : (p : ℤ) ∣ z := by sorry
