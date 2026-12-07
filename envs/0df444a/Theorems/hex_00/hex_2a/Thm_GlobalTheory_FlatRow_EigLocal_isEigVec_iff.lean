-- Prove2me | Theorems.hex_00.hex_2a.Thm_GlobalTheory_FlatRow_EigLocal_isEigVec_iff
-- name    : GlobalTheory.FlatRow.EigLocal.isEigVec_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:36:41.777595+00:00
-- url     : https://prove2.me/theorems/002a4222-19b0-5556-8722-e8c4892d04ce
-- title:
--   Eig Local: is Eig Vec iff
-- statement:
--   The Eig Local construction uses the is Eig Vec iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLieEigenbasisOfLocalizationsAtPrime.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLieEigenbasisOfLocalizationsAtPrime.lean#L89-L92

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLieEigenbasisOfLocalizationsAtPrime
import Theorems.hex_d8.hex_ec.Thm_GlobalTheory_EigBasisExtend_isEigVec_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.FlatRow
open GlobalTheory GlobalTheory.FlatRow GlobalTheory.FlatRow.EigLocal
open GlobalTheory.Serre
variable {R R' O : Type} [CommRing R] [CommRing R'] [CommRing O] {f : R →+* R'} {A : Over (Sp R)} {A' : Over (Sp R')}
  [GrpObj A] [GrpObj A'] {φ : A'.left ⟶ A.left}
variable [IsCommMonObj A] [IsCommMonObj A']

theorem GlobalTheory.FlatRow.EigLocal.isEigVec_iff (a : OAct O A) (χ : O →+* R) (w : Lie a) :
    EigenvectorLieDegree.IsEigVec a χ w.hom ↔ ∀ x, x • w = χ x • w := by sorry
