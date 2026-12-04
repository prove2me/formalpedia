-- Prove2me | Theorems.hex_11.hex_38.Thm_P2M_GlobalTheory_CompanionTheory_GE_ker_thick__chart_796f573e0da6
-- name    : P2M_GlobalTheory_CompanionTheory_GE_ker_thick__chart_796f573e0da6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:21:03.3151+00:00
-- url     : https://prove2.me/theorems/1138f377-d1ce-53ca-855f-435e207cdfda
-- title:
--   P2 M Global Theory Companion Theory GE ker thick  chart 796f573e0da6: P2 M Global Theory Companion Theory GE ker thick  chart 796f573e0da6
-- statement:
--   The P2 M Global Theory Companion Theory GE ker thick  chart 796f573e0da6 construction uses the P2 M Global Theory Companion Theory GE ker thick  chart 796f573e0da6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThickeningSectionHomogeneousForm.lean#L57-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThickeningSectionHomogeneousForm.lean#L57-L77

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_25.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningSectionHomogeneousForm
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace Sp spMap)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE

theorem P2M_GlobalTheory_CompanionTheory_GE_ker_thick__chart_796f573e0da6 : ∀ {R : Type} [CommRing R] (I : Ideal R) (N e : ℕ) (k : Fin (N + 1)),
    (∀ s ∈ (Scheme.Hom.ker (thickι R I N e)).ideal ⟨GlobalTheory.ProjSpace.chart R N k, GlobalTheory.ProjSpace.isAffineOpen_chart R N k⟩,
      ∃ (n : ℕ) (t : MvPolynomial (Fin (N + 1)) R) (ht : t.IsHomogeneous n),
        t ∈ (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R) ∧
        s = GlobalTheory.ProjSpace.formOn (GlobalTheory.ProjSpace.chart R N k) k le_rfl n t ht) ∧
    (∀ (n : ℕ) (t : MvPolynomial (Fin (N + 1)) R) (ht : t.IsHomogeneous n),
      t ∈ (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R) →
      GlobalTheory.ProjSpace.formOn (GlobalTheory.ProjSpace.chart R N k) k le_rfl n t ht ∈
        (Scheme.Hom.ker (thickι R I N e)).ideal ⟨GlobalTheory.ProjSpace.chart R N k, GlobalTheory.ProjSpace.isAffineOpen_chart R N k⟩) := by sorry

alias «GlobalTheory».«CompanionTheory».«GE».«ker_thickι_chart» := P2M_GlobalTheory_CompanionTheory_GE_ker_thick__chart_796f573e0da6
