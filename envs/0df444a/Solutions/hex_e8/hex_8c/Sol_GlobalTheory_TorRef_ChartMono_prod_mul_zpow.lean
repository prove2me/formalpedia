-- Prove2me | solution 1 for GlobalTheory.TorRef.ChartMono.prod_mul_zpow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:34:31.566701+00:00
-- url     : https://prove2.me/submissions/0d61593b-1b2c-4904-b704-f30733fd0b39

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_0e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralLinearFormOnBasis
import Definitions.hex_b4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormRealCombination
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_f0.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizedFanTorsionRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.ChartMono
theorem _root_.solution {G ι : Type} [CommGroup G] (s : Finset ι) (x : ι → G) (y : G) (m : ι → ℤ) :
    ∏ k ∈ s, (x k * y ^ m k) = (∏ k ∈ s, x k) * y ^ (∑ k ∈ s, m k) := by
  classical
  rw [Finset.prod_mul_distrib]
  congr 1
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add]
