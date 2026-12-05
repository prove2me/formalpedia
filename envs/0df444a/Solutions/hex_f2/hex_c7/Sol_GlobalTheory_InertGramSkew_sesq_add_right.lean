-- Prove2me | solution 1 for GlobalTheory.InertGramSkew.sesq_add_right
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:05:05.896269+00:00
-- url     : https://prove2.me/submissions/2649a87c-5bc8-4955-a6b4-44b2f5a7c4a5

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XmApply
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Definitions.hex_35.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlaces
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceUnramifiedSkewSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.InertGramSkew
variable {L : Type} [Field L]
variable (σL : L →+* L) {n : ℕ} (J : Matrix (Fin n) (Fin n) L)
theorem solution (x y₁ y₂ : Fin n → L) : sesq σL J x (y₁ + y₂) = sesq σL J x y₁ + sesq σL J x y₂ := by
  simp only [sesq, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
