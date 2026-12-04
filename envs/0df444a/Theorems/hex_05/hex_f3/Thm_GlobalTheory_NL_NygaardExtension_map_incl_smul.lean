-- Prove2me | Theorems.hex_05.hex_f3.Thm_GlobalTheory_NL_NygaardExtension_map_incl_smul
-- name    : GlobalTheory.NL.NygaardExtension.map_incl_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:17:34.830583+00:00
-- url     : https://prove2.me/theorems/05f31293-de6c-537c-af2d-2abf750b3bb5
-- title:
--   Nygaard Extension: map incl smul
-- statement:
--   The Nygaard Extension construction uses the map incl smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleComparisonOfWachBasis.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleComparisonOfWachBasis.lean#L15-L22

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_b0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulLeft
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_6b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisDD
import Definitions.hex_24.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleComparisonOfWachBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.NygaardExtension

theorem GlobalTheory.NL.NygaardExtension.map_incl_smul {O R R' M : Type} [CommRing O] [CommRing R] [CommRing R'] [Algebra O R]
    [Algebra O R'] [AddCommGroup M] [Module O M] (f : R →ₐ[O] R') (a : R) (y : R ⊗[O] M) :
    TensorProduct.map f.toLinearMap (LinearMap.id : M →ₗ[O] M) (a • y) =
      f a • TensorProduct.map f.toLinearMap (LinearMap.id : M →ₗ[O] M) y := by sorry
