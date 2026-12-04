-- Prove2me | Theorems.hex_29.hex_1f.Thm_GlobalTheory_HeckeNormal_eq_smul_of_normal
-- name    : GlobalTheory.HeckeNormal.eq_smul_of_normal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:39:15.368754+00:00
-- url     : https://prove2.me/theorems/291f765d-4307-5f64-b6fa-c1c2143a261d
-- title:
--   Hecke Normal: eq smul of normal
-- statement:
--   The Hecke Normal construction uses the eq smul of normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceDoubleCosetOperatorSemisimpleTypeSpace.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceDoubleCosetOperatorSemisimpleTypeSpace.lean#L16-L34

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_6f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantHermitianWeightForm
import Definitions.hex_3c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumEqConstMulPetersson
import Definitions.hex_fd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceDoubleCosetOperatorSemisimpleTypeSpace
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
noncomputable section
open GlobalTheory GlobalTheory.HeckeNormal
open GlobalTheory.HeckeStdFacts GlobalTheory.CoefDuty

theorem GlobalTheory.HeckeNormal.eq_smul_of_normal {M : Type} [AddCommGroup M] [Module ℂ M] (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (V : Submodule ℂ M)
    (T S : M →ₗ[ℂ] M) (hpos : ∀ x ∈ V, B x x = 0 → x = 0)
    (hT : ∀ x ∈ V, T x ∈ V) (hS : ∀ x ∈ V, S x ∈ V) (hadj : ∀ x ∈ V, ∀ y ∈ V, B (T x) y = B x (S y))
    (hc : ∀ x ∈ V, T (S x) = S (T x)) {f : M} (hf : f ∈ V) (μ : ℂ)
    (h : T (T f - μ • f) = μ • (T f - μ • f)) : T f = μ • f := by sorry
