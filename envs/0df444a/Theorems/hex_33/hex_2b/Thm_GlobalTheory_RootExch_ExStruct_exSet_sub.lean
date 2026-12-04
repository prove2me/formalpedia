-- Prove2me | Theorems.hex_33.hex_2b.Thm_GlobalTheory_RootExch_ExStruct_exSet_sub
-- name    : GlobalTheory.RootExch.ExStruct.exSet_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:07:12.25306+00:00
-- url     : https://prove2.me/theorems/332b2ef3-99f4-5b7c-9b71-15578e43b707
-- title:
--   Ex Struct: ex Set sub
-- statement:
--   The Ex Struct construction uses the ex Set sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBesselExchangeGroupIffRootExchange.lean#L147-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBesselExchangeGroupIffRootExchange.lean#L147-L170

import Mathlib
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_02.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAdelicVectorDecompositionStatement
import Definitions.hex_49.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousUnitaryRootExchangeMapStatement
import Definitions.hex_b1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBesselExchangeGroupIffRootExchange
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_BesselCompare_cA_inc
import Theorems.hex_9b.hex_26.Thm_GlobalTheory_BesselCompare_hA_add
import Theorems.hex_80.hex_70.Thm_GlobalTheory_BesselCompare_hA_smul
import Theorems.hex_e3.hex_fb.Thm_GlobalTheory_BesselCompare_hA_smul_right
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_BesselCompare_hA_vec
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one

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
open GlobalTheory GlobalTheory.RootExch GlobalTheory.RootExch.ExStruct
open GlobalTheory.BesselCompare (mt_mul mt_one hA_add hA_smul hA_smul_right hA_vec cA_inc)
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
set_option maxHeartbeats 800000

theorem GlobalTheory.RootExch.ExStruct.exSet_sub (d : BesselDatum A B ι) {ε : AE D} (h1 : ε * ε = ε) (h0 : ε * cA D ε = 0) (i) {g : GA D B}
    (hg : g ∈ d.ExSet ε i) : g ∈ kGrp d h0 i := by sorry
