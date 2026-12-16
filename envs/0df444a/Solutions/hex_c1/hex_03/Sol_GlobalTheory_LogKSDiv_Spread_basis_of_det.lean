-- Prove2me | solution 1 for GlobalTheory.LogKSDiv.Spread.basis_of_det
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:44:49.954515+00:00
-- url     : https://prove2.me/submissions/1392c25a-732c-43a2-9472-4b814ac2e61b

import Mathlib
import Definitions.hex_0d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPairDForm
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
import Definitions.hex_60.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeNearImage
import Definitions.hex_28.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpreadGenericEigenFrameAffineOpen
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
set_option autoImplicit false
noncomputable section
open scoped Matrix
attribute [local instance] Over.cartesianMonoidalCategory
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LogKSDiv GlobalTheory.LogKSDiv.Spread
theorem _root_.solution {S : Type} [CommRing S] {n : ℕ} (w : Fin n → Fin n → S)
    (h : IsUnit (Matrix.of fun i j => w j i).det) (cc : Fin n → S) : ∃! a : Fin n → S, cc = ∑ j, a j • w j := by
  set W : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => w j i with hW
  have key : ∀ a : Fin n → S, (∑ j, a j • w j) = W *ᵥ a := by
    intro a; ext i; simp [W, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  refine ⟨W⁻¹ *ᵥ cc, ?_, ?_⟩
  · show cc = _
    rw [key, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]
  · intro a ha
    rw [key] at ha
    rw [ha, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec]
