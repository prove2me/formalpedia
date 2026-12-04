-- Prove2me | Theorems.hex_23.hex_c5.Thm_GlobalTheory_Mem_Isom_IsoMat_conj_mulVec
-- name    : GlobalTheory.Mem.Isom.IsoMat.conj_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:41:28.68048+00:00
-- url     : https://prove2.me/theorems/23c5c207-848b-5d7e-ac3c-9110dd4470fc
-- title:
--   Iso Mat: conj mul Vec
-- statement:
--   The Iso Mat construction uses the conj mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCuspidalIsometryTransportHermitian.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCuspidalIsometryTransportHermitian.lean#L30-L33

import Mathlib
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_d9.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspidalIsometryTransportHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom GlobalTheory.Mem.Isom.IsoMat
open Formalism.UG (cT cT_mul cT_one)
variable {A : Type} [CommRing A] {k n m : ℕ}

theorem GlobalTheory.Mem.Isom.IsoMat.conj_mulVec {r : ℕ} (aP : Matrix (Fin m) (Fin n) A) (aQ : Matrix (Fin n) (Fin m) A)
    (x : Matrix (Fin n) (Fin n) A) (c : Matrix (Fin n) (Fin r) A) (v : Fin m → A) (a : Fin r → A)
    (h : x.mulVec (aQ.mulVec v) = c.mulVec a) : (aP * x * aQ).mulVec v = (aP * c).mulVec a := by sorry
