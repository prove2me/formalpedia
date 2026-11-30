-- Prove2me | solution 1 for GlobalTheory.TypeLeaf.ConjPlace.isOpen_ker_chiBar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:53:31.643652+00:00
-- url     : https://prove2.me/submissions/4d9ddda4-4292-4eee-8026-abbec63daca3

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameFixedAway
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_25.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootsCharpolyPowEqMapPow
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCharpolyEqStatement
import Definitions.hex_c5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReductionTeichmullerEmbeddingAtLocalisatioStatement
import Definitions.hex_35.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildEqOneOfCharpolyUnipotentModLStatement
import Definitions.hex_04.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualRepKerIsOpenStatement
import Definitions.hex_67.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOrderPreservingPowerHomAlgClosurePrimeFielStatement
import Definitions.hex_74.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameGeneratorImageEqCoprimePowStatement
import Definitions.hex_5a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCompatibleConjugationRepresentationStatement
import Definitions.hex_82.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameAnyAtPlaceStatement
import Definitions.hex_07.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameOfFrobeniusDense
import Theorems.hex_37.hex_4d.Thm_GlobalTheory_TypeLeaf_ConjPlace_chiBar_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TypeLeaf GlobalTheory.TypeLeaf.ConjPlace
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.TameLabels GlobalTheory.AntiRamConj GlobalTheory.TwistDet
open scoped Pointwise
namespace GlobalTheory.TypeLeaf.ConjPlace
theorem _root_.solution (D : D7) (i : D.nd.Loc) : IsOpen ((chiBar D i).ker : Set (G D.host.E D.nd.Om)) := by
  have h := (isAdic_iff.1 (D.nd.O_adic i)).1 1
  rw [pow_one] at h
  have hc : Continuous fun s : G D.host.E D.nd.Om => chi1 D.nd i s - 1 := (D.nd.chi_cont i 1).sub continuous_const
  have e : ((chiBar D i).ker : Set (G D.host.E D.nd.Om)) =
      (fun s => chi1 D.nd i s - 1) ⁻¹' (IsLocalRing.maximalIdeal (D.nd.O i) : Set (D.nd.O i)) := by
    ext s
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, chiBar_val, Units.val_one, Set.mem_preimage,
      SetLike.mem_coe, ← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero,
      map_eq_one_iff _ (D.naut.kFbar i).injective]
  rw [e]
  exact h.preimage hc
end GlobalTheory.TypeLeaf.ConjPlace
