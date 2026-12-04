-- Prove2me | Theorems.hex_09.hex_b6.Thm_GlobalTheory_ParahoricPure_mem_span_sum
-- name    : GlobalTheory.ParahoricPure.mem_span_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:43:26.275794+00:00
-- url     : https://prove2.me/theorems/09b6a38a-3904-5488-a059-85c8e52c8508
-- title:
--   Parahoric Pure: mem span sum
-- statement:
--   The Parahoric Pure construction uses the mem span sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParahoricSchwartzMemSpanDatumTranslates.lean#L79-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParahoricSchwartzMemSpanDatumTranslates.lean#L79-L210

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_39.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSchwartzVanishOffTranslates
import Definitions.hex_15.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumCharDetFixHyperplaneEqZero
import Definitions.hex_3e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSchwartzMemSpanDatumTranslates
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
open GlobalTheory GlobalTheory.ParahoricPure

theorem GlobalTheory.ParahoricPure.mem_span_sum (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] (r t : ℕ)
    (ϖ : O) (hϖ : Irreducible ϖ) (ξ : (IsLocalRing.ResidueField O)ˣ →* ℂˣ) (hξ : ξ ≠ 1)
    (Φ Φ₀ : Matrix (Fin r ⊕ Fin t) (Fin r) K → ℂ)
    (H0 : ∀ (z : Matrix (Fin r ⊕ Fin t) (Fin r) O) (u : (IsLocalRing.ResidueField O)ˣ),
      (z.map (IsLocalRing.residue O)).toRows₂ = 0 →
      (u : IsLocalRing.ResidueField O) = (z.map (IsLocalRing.residue O)).toRows₁.det →
      Φ₀ (z.map (algebraMap O K)) = ((ξ u : ℂˣ) : ℂ)⁻¹)
    (H1 : ∀ m, Φ₀ m ≠ 0 → ∃ z : Matrix (Fin r ⊕ Fin t) (Fin r) O, m = z.map (algebraMap O K) ∧
      (z.map (IsLocalRing.residue O)).toRows₂ = 0 ∧ IsUnit (z.map (IsLocalRing.residue O)).toRows₁.det)
    (H2 : ∃ N : ℕ, (∀ m (z : Matrix (Fin r ⊕ Fin t) (Fin r) O), Φ (m + (ϖ ^ N • z).map (algebraMap O K)) = Φ m) ∧
      ∀ m, Φ m ≠ 0 → ∃ z : Matrix (Fin r ⊕ Fin t) (Fin r) O, algebraMap O K (ϖ ^ N) • m = z.map (algebraMap O K))
    (H3 : ∀ h : GL (Fin r ⊕ Fin t) O, (h.val.map (IsLocalRing.residue O)).toBlocks₂₁ = 0 →
      ∀ m m' : Matrix (Fin r ⊕ Fin t) (Fin r) K,
        Φ (h.val.map (algebraMap O K) * m) * Φ₀ m' = Φ m * Φ₀ (h.val.map (algebraMap O K) * m')) :
    Φ ∈ Submodule.span ℂ {Ψ | ∃ γ : GL (Fin r) K, Ψ = fun m => Φ₀ (m * γ.val)} := by sorry
