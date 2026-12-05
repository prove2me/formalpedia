-- Prove2me | Theorems.hex_31.hex_00.Thm_GlobalTheory_T_heckeStableLocalLattice_of_rationalIntegrality
-- name    : GlobalTheory.T.heckeStableLocalLattice_of_rationalIntegrality
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:36:26.927711+00:00
-- url     : https://prove2.me/theorems/31004623-622d-5b1e-903b-37638127ffb0
-- title:
--   T: hecke Stable Local Lattice of rational Integrality
-- statement:
--   The T construction uses the hecke Stable Local Lattice of rational Integrality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeStableLocalLatticeOfRationalIntegralityStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeStableLocalLatticeOfRationalIntegralityStatement.lean#L9-L10

import Mathlib
import Definitions.hex_4c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeStableLocalLatticeOfRationalIntegrality
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_62.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeStableLocalLatticeOfRationalIntegralityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeStableLocalLattice_of_rationalIntegrality : ∀ (D : D7) (M : MtFam D) (Tn : NormalizedLocalCompatibility D M) (Q : D.what₂.places.Pl → Finset (PlE D.host)), (∀ i, D.nd.Q i = Q (D.nd.w i)) → (∀ j h1 h2 w, D.what₂.muAt w ≠ D.what₂.mu0 → LatInt D M (Q w) j h1 h2 w) → ∀ j w, 1 ≤ j → j ≤ D.R.m → D.what₂.muAt w ≠ D.what₂.mu0 → GlobalTheory.EtaJoin.LatStable Tn.B j w := by sorry
