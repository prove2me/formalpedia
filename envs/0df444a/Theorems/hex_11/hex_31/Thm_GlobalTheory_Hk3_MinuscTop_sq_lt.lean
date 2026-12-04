-- Prove2me | Theorems.hex_11.hex_31.Thm_GlobalTheory_Hk3_MinuscTop_sq_lt
-- name    : GlobalTheory.Hk3.MinuscTop.sq_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:35:52.516868+00:00
-- url     : https://prove2.me/theorems/11310bd2-1f71-5c6f-a76d-98668c1f0f1c
-- title:
--   Minusc Top: sq lt
-- statement:
--   The Minusc Top construction uses the sq lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ElementaryDivisorsMulMinusculeTopTerm.lean#L63-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ElementaryDivisorsMulMinusculeTopTerm.lean#L63-L98

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTerm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.MinuscTop
variable {n : ℕ}

theorem GlobalTheory.Hk3.MinuscTop.sq_lt {d d' : Fin n → ℕ} (hd' : Antitone d') (htot : ∑ i, d' i = ∑ i, d i)
    (hT : ∀ j : ℕ, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j ≤ (i : ℕ)), d i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => j ≤ (i : ℕ)), d' i) :
    d' = d ∨ ∑ i, d' i ^ 2 < ∑ i, d i ^ 2 := by sorry
