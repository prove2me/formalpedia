-- Prove2me | solution 1 for GlobalTheory.TorsRepMap.nsmul_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:21.236971+00:00
-- url     : https://prove2.me/submissions/4dbff21a-c04f-43b6-965f-ddb33075938e

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_cb.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePairIff
import Definitions.hex_c3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionDescentFiniteEtaleCoverStatement
import Definitions.hex_59.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionToG
import Definitions.hex_6f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomExtOfIsFinite
import Definitions.hex_4a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAdicColimitOfIsFiniteNoetherian
import Definitions.hex_aa.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePartImageGenericStatement
import Definitions.hex_a9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartImagePullbackStatement
import Definitions.hex_40.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionRepresentableFiniteEtaleStatement
import Definitions.hex_9e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPtsEquiv
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionHomImage
import Theorems.hex_5f.hex_39.Thm_GlobalTheory_TorsionFormCompare_isZero_one
import Theorems.hex_13.hex_30.Thm_GlobalTheory_TorsionFormCompare_isZero_unique
import Theorems.hex_c8.hex_88.Thm_GlobalTheory_TorusModel_isAdd_unique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsRepMap
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorsionFormCompare GlobalTheory.TorusModel GlobalTheory.FieldRestrictionTest
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
variable {Gt : Over (Sp R)} [GrpObj Gt] {Φ : ∀ T, (T ⟶ Gt) ≃ GtPt D T}
theorem solution (hΦ : Represents Φ) (k : ℕ) {T : Over (Sp R)} (x : T ⟶ Gt) {h : GtPt D T}
    (H : GtPt.IsNsmul k (Φ T x) h) : h = Φ T (x ^ k) := by
  obtain ⟨u, u0, us, rfl⟩ := H
  have : ∀ i : Fin (k + 1), u i = Φ T (x ^ (i : ℕ)) := fun i => by
    induction i using Fin.induction with
    | zero => exact isZero_unique u0 (by simpa using isZero_one hΦ T)
    | succ i ih =>
      have h := us i
      rw [ih] at h
      rw [Fin.val_succ, pow_succ]
      exact isAdd_unique h (hΦ.2 T _ _)
  exact this (Fin.last k)
