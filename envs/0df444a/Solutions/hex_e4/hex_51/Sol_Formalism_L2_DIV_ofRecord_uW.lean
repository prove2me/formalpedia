-- Prove2me | solution 1 for Formalism.L2.DIV.ofRecord_uW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:07:26.078747+00:00
-- url     : https://prove2.me/submissions/bc0c6fed-896f-48fe-af55-0e42b049b45e

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
variable {p : ℕ} (hh : Formalism.MainNotions.G.hP D p = (ofRecord D L Del h0).hP p)
omit hh
namespace Formalism.L2.DIV
theorem _root_.solution (hDel : D.s.Del = (Del : ℚ)) (u : D.what₂.Word) (z : Bool × HH D) (i : Fin D.R.k) :
    (ofRecord D L Del h0).uW (letterOf D L Del h0 u) z i = (D.hcW u (tauPl D z)).u i := by
  have hk : 5 ≤ D.R.k := by have := D.R.m_add_three_le_k; have := D.R.two_le_m; omega
  unfold NumDatum.uW
  by_cases h : 1 ≤ i.1 ∧ i.1 + 1 < D.R.k
  · rw [dif_pos (show 1 ≤ i.1 ∧ i.1 + 1 < (ofRecord D L Del h0).R.k from h)]
    have key := D.s.u_letter u (tauPl D z) (i.1 - 1) (by omega)
    have hi : (⟨i.1 - 1 + 1, by omega⟩ : Fin D.R.k) = i := Fin.ext (by show i.1 - 1 + 1 = i.1; omega)
    rw [hi] at key
    rw [key, D.hcW_v, hDel]
  · rw [dif_neg (show ¬ (1 ≤ i.1 ∧ i.1 + 1 < (ofRecord D L Del h0).R.k) from h)]
    have hi : i.1 = 0 ∨ i.1 = D.R.k - 1 := by have := i.2; omega
    rcases hi with hi | hi
    · have e : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [e]
      exact (D.hcW_first u _ (by omega)).symm
    · have e : i = ⟨D.R.k - 1, by omega⟩ := Fin.ext hi
      rw [e]
      exact (D.hcW_last u _ (by omega)).symm
end Formalism.L2.DIV
