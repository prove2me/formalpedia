-- Prove2me | Theorems.hex_3f.hex_1f.Thm_GlobalTheory_FlagAmple_PlkLoc_LowerTri_exists_lower_of_rows
-- name    : GlobalTheory.FlagAmple.PlkLoc.LowerTri.exists_lower_of_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:49:31.161476+00:00
-- url     : https://prove2.me/theorems/3f1f2d07-ecc1-58fa-b46c-fa548af6474a
-- title:
--   Lower Tri: exists lower of rows
-- statement:
--   The Lower Tri construction uses the exists lower of rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerMatricesLowerTriangular.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerMatricesLowerTriangular.lean#L20-L32

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Definitions.hex_36.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoordNeZero
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_7d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerMatricesLowerTriangular
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.PlkLoc GlobalTheory.FlagAmple.PlkLoc.LowerTri
open GlobalTheory.FlagEmb

theorem GlobalTheory.FlagAmple.PlkLoc.LowerTri.exists_lower_of_rows {K : Type} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) (hB : IsUnit B.det)
    (h : ∀ i : Fin n, ∃ c : Fin n → K, (∀ l, i < l → c l = 0) ∧ A i = Matrix.vecMul c B) :
    ∃ L : Matrix (Fin n) (Fin n) K, A = L * B ∧ ∀ i l, i < l → L i l = 0 := by sorry
