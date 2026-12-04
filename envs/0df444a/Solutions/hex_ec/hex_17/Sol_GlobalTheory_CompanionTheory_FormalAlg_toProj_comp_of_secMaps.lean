-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.toProj_comp_of_secMaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:49:08.40469+00:00
-- url     : https://prove2.me/submissions/6c5dbb06-d7bd-4cbc-9fb2-3b2ff4fde667

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_2c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystem
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e7.hex_c4.Thm_GlobalTheory_ProjSpace_toProj_eq_of_secMaps
import Theorems.hex_f9.hex_69.Thm_GlobalTheory_ProjSpace_toProj_secPull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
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
namespace GlobalTheory.CompanionTheory.FormalAlg
theorem _root_.solution {R : Type} [CommRing R] {M : ℕ} {Y Z : Scheme.{0}} {L : LB Y} {B : LB Z}
    (g : Z ⟶ Y) (f : Y ⟶ Spec (CommRingCat.of R)) (f' : Z ⟶ Spec (CommRingCat.of R)) (hf : g ≫ f = f')
    (s : Fin (M + 1) → L.Sec) (t : Fin (M + 1) → B.Sec) (hs : ⨆ i, nonzeroLocus (s i) = ⊤)
    (ht : ⨆ i, nonzeroLocus (t i) = ⊤) (w : LB.Iso B (L.pull g))
    (h : ∀ l, SecMaps w (t l) (Cartier.secPull (s l) g)) : g ≫ toProj f s hs = toProj f' t ht := by
  subst hf
  rw [← toProj_secPull hs g]
  exact toProj_eq_of_secMaps ht _ h
end GlobalTheory.CompanionTheory.FormalAlg
