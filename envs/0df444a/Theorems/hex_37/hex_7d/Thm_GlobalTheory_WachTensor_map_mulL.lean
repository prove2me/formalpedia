-- Prove2me | Theorems.hex_37.hex_7d.Thm_GlobalTheory_WachTensor_map_mulL
-- name    : GlobalTheory.WachTensor.map_mulL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:24:28.780008+00:00
-- url     : https://prove2.me/theorems/377dae3e-9ce5-55a6-92ad-d44b70cd6f4b
-- title:
--   Wach Tensor: map mul L
-- statement:
--   The Wach Tensor construction uses the map mul L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBasisDD.lean#L33-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBasisDD.lean#L33-L45

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnitDualParts
import Definitions.hex_02.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GammaStableInverse
import Definitions.hex_c0.hex_41.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachLettersFree
import Definitions.hex_e9.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CrystallineSubrepresentation
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_35.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoEquivariant
import Definitions.hex_6b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisDD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachTensor
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.UnitDualParts GlobalTheory.EtaleExact
variable {O : Type} [CommRing O] (R : Type) [CommRing R] [Algebra O R] {M M' M'' : Type}
    [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M'] [AddCommGroup M''] [Module O M'']

theorem GlobalTheory.WachTensor.map_mulL (m : M ⊗[O] M' →ₗ[O] M'') (f : R →ₐ[O] R) (a : M →ₗ[O] M) (a' : M' →ₗ[O] M')
    (a'' : M'' →ₗ[O] M'') (h : ∀ x y, m (a x ⊗ₜ[O] a' y) = a'' (m (x ⊗ₜ[O] y)))
    (x : R ⊗[O] M) (y : R ⊗[O] M') :
    TensorProduct.map f.toLinearMap a'' (mulL R m x y) =
      mulL R m (TensorProduct.map f.toLinearMap a x) (TensorProduct.map f.toLinearMap a' y) := by sorry
