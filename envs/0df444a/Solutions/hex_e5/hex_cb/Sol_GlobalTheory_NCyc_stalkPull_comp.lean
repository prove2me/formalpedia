-- Prove2me | solution 1 for GlobalTheory.NCyc.stalkPull_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T23:29:54.591809+00:00
-- url     : https://prove2.me/submissions/e4676b65-edd0-4031-b9a7-af181c759e9c

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_4c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.NCyc
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {O : Type} [CommRing O] [HenselianLocalRing O] [IsSepClosed (ResidueField O)] (K : Type) [Field K] [Algebra O K]
variable [IsAlgClosed K] [FaithfulSMul O K] [Algebra.IsAlgebraic O K]
variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of O))
variable {p} {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of O)}
namespace GlobalTheory.NCyc
theorem _root_.solution {Z : Scheme.{0}} {r : Z ⟶ Spec (CommRingCat.of O)} (f : X ⟶ Y) (hf : f ≫ q = p) (g : Y ⟶ Z)
    (hg : g ≫ r = q) {x : SpecialPoint p} {y : SpecialPoint q} {z : SpecialPoint r} (L : StrictLoc X x.1)
    (M : StrictLoc Y y.1) (N : StrictLoc Z z.1) (h : L.scheme ⟶ M.scheme) (hh : h ≫ M.toX = L.toX ≫ f)
    (k : M.scheme ⟶ N.scheme) (hk : k ≫ N.toX = M.toX ≫ g) (n : ℕ) :
    stalkPull R K (f ≫ g) (by rw [Category.assoc, hg, hf]) L N (h ≫ k)
        (by rw [Category.assoc, hk, ← Category.assoc, hh, Category.assoc]) n =
      (stalkPull R K f hf L M h hh n).comp (stalkPull R K g hg M N k hk n) := by
  change GlobalTheory.Et.pull R n (gfibMap K (h ≫ k) _) = (GlobalTheory.Et.pull R n (gfibMap K h _)).comp (GlobalTheory.Et.pull R n (gfibMap K k _))
  rw [gfibMap_comp K h _ k _, GlobalTheory.Et.pull_comp]
end GlobalTheory.NCyc
