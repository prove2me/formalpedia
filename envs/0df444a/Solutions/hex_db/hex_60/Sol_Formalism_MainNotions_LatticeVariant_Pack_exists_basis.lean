-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.Pack.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:20:23.894422+00:00
-- url     : https://prove2.me/submissions/c1513959-f406-4f65-ae54-11542fa8821c

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_1a.hex_a8.Thm_Formalism_MainNotions_LatticeVariant_span_basis_eq
import Theorems.hex_d8.hex_26.Thm_Formalism_MainNotions_LatticeVariant_linearIndependent_basis_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
open scoped TensorProduct
open Classical
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
  {i : X.Tw} {j : ℕ} {b : Bool} (p : Pack Y i j b)
namespace Formalism.MainNotions.LatticeVariant
namespace Pack
theorem _root_.solution : ∃ (n : ℕ) (_ : Module.Basis (Fin n) (X.O i) p.B), Nonempty (Fin n ≃ ↥p.S) := by
  have : Module.Finite (X.O i) p.B := Module.Finite.iff_fg.2 p.fg
  have : Module.IsTorsionFree (X.O i) (Y.Fm i j b) :=
    Module.IsTorsionFree.trans_faithfulSMul (X.O i) (FractionRing (X.O i)) (Y.Fm i j b)
  obtain ⟨n, β⟩ := Module.basisOfFiniteTypeTorsionFree' (R := X.O i) (M := p.B)
  refine ⟨n, β, ?_⟩
  have h1 : LinearIndependent (FractionRing (X.O i)) (fun t => (β t : Y.Fm i j b)) :=
    (LinearIndependent.iff_fractionRing (X.O i) (FractionRing (X.O i))).1 (linearIndependent_basis_coe β)
  have h2 : LinearIndependent (FractionRing (X.O i)) (fun a : ↥p.S => p.A (Y.th i j b a)) :=
    (LinearIndependent.iff_fractionRing (X.O i) (FractionRing (X.O i))).1 p.li
  have e1 := finrank_span_eq_card h1
  have e2 := finrank_span_eq_card h2
  have hs : Submodule.span (FractionRing (X.O i)) (Set.range fun t => (β t : Y.Fm i j b)) =
      Submodule.span (FractionRing (X.O i)) (Set.range fun a : ↥p.S => p.A (Y.th i j b a)) := by
    rw [← Submodule.span_span_of_tower (X.O i), span_basis_eq β, ← p.spn, Set.image_eq_range]
    rfl
  exact ⟨Fintype.equivOfCardEq (by rw [← e1, hs, e2])⟩
end Pack
end Formalism.MainNotions.LatticeVariant
