-- Prove2me | Theorems.hex_09.hex_8d.Thm_GlobalTheory_CompanionTheory_Sa2Prod_det_trunc
-- name    : GlobalTheory.CompanionTheory.Sa2Prod.det_trunc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:12:58.804628+00:00
-- url     : https://prove2.me/theorems/098d0ed6-a897-5c1b-9c95-e6643b955a65
-- title:
--   Sa2 Prod: det trunc
-- statement:
--   The Sa2 Prod construction uses the det trunc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean#L48-L60

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Sa2Prod
open Matrix Formalism.UG
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CompanionTheory.Sa2Prod.det_trunc {d : R} (hd : d * d = d) {A : Matrix n n R} (hA : A.det = 1) :
    (trunc d A).det = 1 := by sorry
