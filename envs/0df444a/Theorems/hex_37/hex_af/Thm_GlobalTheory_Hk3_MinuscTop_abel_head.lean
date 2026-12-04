-- Prove2me | Theorems.hex_37.hex_af.Thm_GlobalTheory_Hk3_MinuscTop_abel_head
-- name    : GlobalTheory.Hk3.MinuscTop.abel_head
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:36:07.316305+00:00
-- url     : https://prove2.me/theorems/37af1809-b0d9-5758-b721-f3fe5d8d8b65
-- title:
--   Minusc Top: abel head
-- statement:
--   The Minusc Top construction uses the abel head property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ElementaryDivisorsMulMinusculeTopTerm.lean#L41-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ElementaryDivisorsMulMinusculeTopTerm.lean#L41-L61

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

theorem GlobalTheory.Hk3.MinuscTop.abel_head (a x : Fin n → ℤ) (ha : Antitone a)
    (hH : ∀ j : ℕ, 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), x i) (j : ℕ) (hj : j ≤ n) (c : ℤ)
    (hc : ∀ i : Fin n, (i : ℕ) < j → c ≤ a i) :
    c * ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), x i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), x i * a i := by sorry
