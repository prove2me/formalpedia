-- Prove2me | Theorems.hex_1c.hex_92.Thm_GlobalTheory_CompanionTheory_FormalAlg_app_eq_zero_of_thickenings
-- name    : GlobalTheory.CompanionTheory.FormalAlg.app_eq_zero_of_thickenings
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:04:56.164616+00:00
-- url     : https://prove2.me/theorems/1c9268b3-57b8-595c-af8f-ffb4d2573c99
-- title:
--   Formal Alg: app eq zero of thickenings
-- statement:
--   The Formal Alg construction uses the app eq zero of thickenings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalSectionsCompatibleSystem.lean#L200-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalSectionsCompatibleSystem.lean#L200-L228

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_2c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystem
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg

theorem GlobalTheory.CompanionTheory.FormalAlg.app_eq_zero_of_thickenings {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (hc : IsAdicComplete I R) (X : Over (Spec (CommRingCat.of R))) (hX : IsProper X.hom) {M : ℕ}
    (j : X.left ⟶ PSpace R M) (T : ℕ → Scheme.{0}) (b : ∀ e, T e ⟶ X.left)
    (p : ∀ e, T e ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))
    (hb : ∀ e, IsPullback (b e) (p e) X.hom (thick R I e)) (hq : ∀ e, QuasiCompact (b e ≫ j))
    [IsClosedImmersion j]
    (F : MvPolynomial (Fin (M + 1)) R) (hF : F.IsHomogeneous 2)
    (h : ∀ e i, ((b e ≫ j).app (chart R M i)).hom (MvPolynomial.aeval (ratio R M i) F) = 0) (i : Fin (M + 1)) :
    (j.app (chart R M i)).hom (MvPolynomial.aeval (ratio R M i) F) = 0 := by sorry
