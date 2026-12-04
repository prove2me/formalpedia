-- Prove2me | solution 1 for GlobalTheory.FinAdIdent.exists_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:31:45.305631+00:00
-- url     : https://prove2.me/submissions/6c884a3d-5a75-42ae-bdb8-d3b58fe3ea6c

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_dc.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairGluing_ExistsDenLe
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.IsometryCarriesCharacter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinAdIdent
variable {D : D7}
namespace GlobalTheory.FinAdIdent
theorem _root_.solution {A : Type} [CommRing A] {m n : ℕ} {j : Matrix (Fin m) (Fin n) A} (h : Function.Bijective j.mulVec) :
    ∃ j' : Matrix (Fin n) (Fin m) A, j * j' = 1 ∧ j' * j = 1 := by
  let e := LinearEquiv.ofBijective (Matrix.mulVecLin j) h
  have he : ∀ y, j.mulVec (e.symm y) = y := fun y => e.apply_symm_apply y
  have he' : ∀ x, e.symm (j.mulVec x) = x := fun x => e.symm_apply_apply x
  refine ⟨LinearMap.toMatrix' (e.symm : (Fin m → A) →ₗ[A] (Fin n → A)), ?_, ?_⟩
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun y => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, Matrix.one_mulVec]
    exact he y
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun x => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, Matrix.one_mulVec]
    exact he' x
end GlobalTheory.FinAdIdent
