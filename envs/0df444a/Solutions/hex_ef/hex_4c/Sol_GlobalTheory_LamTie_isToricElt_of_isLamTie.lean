-- Prove2me | solution 1 for GlobalTheory.LamTie.isToricElt_of_isLamTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:29:10.649206+00:00
-- url     : https://prove2.me/submissions/f71f206a-3f5a-44c8-9d50-643b420dc485

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_60.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricCharacterIsCMHostValueDatumStatement
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsToricEltOfIsLamTie
import Theorems.hex_ee.hex_cf.Thm_GlobalTheory_T_isHostDatum_kap_lam0_of_ok


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
open GlobalTheory GlobalTheory.LamTie
namespace GlobalTheory.LamTie
theorem _root_.solution : ∀ (D : D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (Z : LamDat D), Z.Ok →
    IsLamTie X Z → IsToricElt X ∧ ∀ i, X.NonzeroIndexPlace i → ∀ lam : X.abelian₂ i, ∃ s : ℤ, BlochKatoReduction.Gen.SOk X i lam s := by
  intro D N X Z hZ h
  refine ⟨fun i hi => ?_, fun i hi lam => ?_⟩
  · obtain ⟨hS, ι, hι, hl⟩ := h i hi
    refine ⟨ι, hι, fun lam s hs => ?_⟩
    obtain ⟨j, a, s', ⟨-, hs', hv⟩, u, hu, hQ⟩ := hl lam
    obtain rfl : s = s' := by
      have h1 := hs.1
      have h2 := hs'.1
      omega
    have h1 : 1 ≤ s := by exact_mod_cast hs.2.1
    exact ⟨_, inferInstance, phi D.host, Z.kap j a s, cond0 D.host Z.w0, Z.lam0 (X.l i) j a, u,
      GlobalTheory.T.isHostDatum_kap_lam0_of_ok D Z hZ (X.l i) j a s h1 hs.2.2, hS, hv, hu, hQ⟩
  · obtain ⟨-, ι, -, hl⟩ := h i hi
    obtain ⟨j, a, s, ⟨-, hs, -⟩, -⟩ := hl lam
    exact ⟨s, hs⟩
end GlobalTheory.LamTie
