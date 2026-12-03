-- Prove2me | solution 1 for Formalism.L2.Col.exists_le_maxGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:05:15.969251+00:00
-- url     : https://prove2.me/submissions/60f46afe-6733-4391-890d-9d0eb5986cf4

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_7e.hex_a0.Thm_Formalism_L2_Col_eigAt_le
import Theorems.hex_4a.hex_ec.Thm_Formalism_L2_Col_commute_hAlg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_2c.hex_2d.Thm_Formalism_L2_NCov_algebraMap_end_eq
import Theorems.hex_c8.hex_83.Thm_Formalism_L2_NCov_maxGen_smul_one
import Theorems.hex_76.hex_4b.Thm_Formalism_L2_NCov_mem_maxGen_add
import Theorems.hex_7d.hex_47.Thm_Formalism_L2_NCov_mem_maxGen_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
variable {O K V I : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
variable {op : I → End K V}
namespace Formalism.L2.Col
theorem _root_.solution (hc : PairComm op) (x : I → K) (t : hAlg O op) :
    ∃ μ, eigAt op x ≤ (t : End K V).maxGenEigenspace μ := by
  obtain ⟨t, ht⟩ := t
  induction ht using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨x i, eigAt_le op x i⟩
  | algebraMap r =>
    refine ⟨algebraMap O K r, ?_⟩
    change _ ≤ (algebraMap O (End K V) r).maxGenEigenspace _
    rw [algebraMap_end_eq, maxGen_smul_one]
    exact le_top
  | add a b ha hb iha ihb =>
    obtain ⟨α, hα⟩ := iha
    obtain ⟨β, hβ⟩ := ihb
    exact ⟨α + β, fun v hv => mem_maxGen_add (commute_hAlg hc ha hb) (hα hv) (hβ hv)⟩
  | mul a b ha hb iha ihb =>
    obtain ⟨α, hα⟩ := iha
    obtain ⟨β, hβ⟩ := ihb
    exact ⟨α * β, fun v hv => mem_maxGen_mul (commute_hAlg hc ha hb) (hα hv) (hβ hv)⟩
end Formalism.L2.Col
