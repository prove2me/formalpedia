-- Prove2me | Theorems.hex_10.hex_0b.Thm_GlobalTheory_BesselDecomp_vecA_sum
-- name    : GlobalTheory.BesselDecomp.vecA_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:14:52.688411+00:00
-- url     : https://prove2.me/theorems/100b76ba-9d7e-5455-825c-7f7c573aaedd
-- title:
--   Bessel Decomp: vec A sum
-- statement:
--   The Bessel Decomp construction uses the vec A sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BesselDatumAdelicVectorDecomposition.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BesselDatumAdelicVectorDecomposition.lean#L88-L90

import Mathlib
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_dc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAdelicVectorDecomposition
import Theorems.hex_9b.hex_26.Thm_GlobalTheory_BesselCompare_hA_add
import Theorems.hex_80.hex_70.Thm_GlobalTheory_BesselCompare_hA_smul
import Theorems.hex_ac.hex_9d.Thm_GlobalTheory_BesselCompare_hA_sum
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_BesselCompare_hA_vec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselDecomp
open GlobalTheory.BesselCompare (hA_add hA_smul hA_sum hA_vec hD_swap_zero)
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}

theorem GlobalTheory.BesselDecomp.vecA_sum {n : ℕ} (c : Fin n → D.host.E) (v : Fin n → B.V) :
    vecA B (∑ i, c i • v i) = ∑ i, incA D (c i) • vecA B (v i) := by sorry
