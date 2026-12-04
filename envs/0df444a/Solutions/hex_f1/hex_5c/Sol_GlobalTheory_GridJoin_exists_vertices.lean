-- Prove2me | solution 1 for GlobalTheory.GridJoin.exists_vertices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:05:32.648491+00:00
-- url     : https://prove2.me/submissions/8cd983a1-7a26-444d-894e-3fe58f365571

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace
import Theorems.hex_db.hex_0c.Thm_GlobalTheory_GridJoin_SameSp_refl
import Theorems.hex_ea.hex_7e.Thm_GlobalTheory_GridJoin_SameL_refl
import Theorems.hex_77.hex_e1.Thm_GlobalTheory_GridJoin_SameL_isV
import Theorems.hex_cc.hex_67.Thm_GlobalTheory_GridJoin_exists_sameL
import Theorems.hex_35.hex_90.Thm_GlobalTheory_GridJoin_exists_orthogonalSum_lattice_sameLatticedSpace
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_9d.hex_89.Thm_GlobalTheory_ChiGrid_GridData_isV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
open GlobalTheory.ChiGrid GlobalTheory.VolRatioCompare
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts}
namespace GlobalTheory.GridJoin
theorem _root_.solution (G : GridData L sc) : ∃ sp : Vertices L (G.pl.stA sc) (G.pl.stAbar sc),
    (∀ X, SameL (G.node X) ((⟨G.pl, G.ch, sp⟩ : GridData L sc).node X)) ∧
    ∀ X : Node, X.InRange D.R.m → (∀ j, X ≠ .grid 0 j) →
      (((⟨G.pl, G.ch, sp⟩ : GridData L sc).Λ X : Set _) = L0c D ((⟨G.pl, G.ch, sp⟩ : GridData L sc).V X)) := by
  classical
  choose f hf hfL using fun X : LSp D => exists_sameL X
  have hV : ∀ i j, SameL (vtxOf L G.sp.Vs i j) (vtxOf L (fun i j => f (G.sp.Vs i j)) i j) := by
    intro i j
    cases i with
    | zero => exact SameL.refl _
    | succ i => exact hf _
  have hXo : ∀ j, SameL (xOf (G.sp.P D.R.m) G.sp.Xs j) (xOf (f (G.sp.P D.R.m)) (fun j => f (G.sp.Xs j)) j) := by
    intro j
    cases j with
    | zero => exact hf _
    | succ j => exact hf _
  obtain ⟨d0, hd0⟩ := exists_orthogonalSum_lattice_sameLatticedSpace (SameL.refl ⟨Yc D 0, L.ΛY 0⟩) (hf (G.sp.P 0)) G.sp.dec0 _ G.sp.lat0
  choose cD hcD using fun i (h : 1 ≤ i) (h' : i ≤ D.R.m) =>
    exists_orthogonalSum_lattice_sameLatticedSpace (hf (G.sp.P i)) (hV i 0) (G.sp.colDec i h h') _ (G.sp.colLat i h h')
  choose rD hrD using fun j (h : j + 1 < D.R.m) =>
    exists_orthogonalSum_lattice_sameLatticedSpace (hf (G.sp.Xs (j + 1))) (hV D.R.m (j + 1)) (G.sp.rowDecS j h) _ (G.sp.rowLat j h)
  obtain ⟨tD, htD⟩ := exists_orthogonalSum_lattice_sameLatticedSpace (hV D.R.m D.R.m) (hXo D.R.m) G.sp.topDec _ G.sp.topLat
  refine ⟨{
      Vs := fun i j => f (G.sp.Vs i j), P := fun i => f (G.sp.P i), Xs := fun j => f (G.sp.Xs j),
      V_is := fun i j h1 h2 h3 => (hf _).isV (G.sp.V_is i j h1 h2 h3),
      P_is := fun i h => (hf _).isV (G.sp.P_is i h),
      X_is := fun j h1 h2 => (hf _).isV (G.sp.X_is j h1 h2),
      dec0 := d0, lat0 := hd0, colDec := cD, colLat := hcD, rowDecS := rD, rowLat := hrD,
      topDec := tD, topLat := htD }, ?_, ?_⟩
  · intro X
    cases X with
    | grid i j => exact hV i j
    | core i => exact hf _
    | top j => exact hXo j
  · intro X hX h0
    have hsd := (G.isV hX h0).sd
    cases X with
    | grid i j =>
      cases i with
      | zero => exact absurd rfl (h0 j)
      | succ i => exact hfL _ hsd
    | core i => exact hfL _ hsd
    | top j =>
      cases j with
      | zero => exact hfL _ hsd
      | succ j => exact hfL _ hsd
end GlobalTheory.GridJoin
