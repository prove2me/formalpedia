-- Prove2me | Theorems.hex_37.hex_d6.Thm_GlobalTheory_T_heckeStableLocalLattice_of_integral
-- name    : GlobalTheory.T.heckeStableLocalLattice_of_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:36:28.114159+00:00
-- url     : https://prove2.me/theorems/37d6d233-83cd-46df-99c1-886a6218e3d4
-- title:
--   T: hecke Stable Local Lattice of integral
-- statement:
--   The T construction uses the hecke Stable Local Lattice of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeStableLocalLatticeOfIntegralStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeStableLocalLatticeOfIntegralStatement.lean#L9-L10

import Mathlib
import Definitions.hex_d2.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeStableLocalLatticeOfIntegral
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_77.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeStableLocalLatticeOfIntegralStatement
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

theorem GlobalTheory.T.heckeStableLocalLattice_of_integral : ∀ (D : D7) (M : MtFam D) (B : NLocBase D M) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (w : D.what₂.places.Pl), LatInt D M (B.Qc j w) j h1 h2 w → LatStable B j w := by sorry
