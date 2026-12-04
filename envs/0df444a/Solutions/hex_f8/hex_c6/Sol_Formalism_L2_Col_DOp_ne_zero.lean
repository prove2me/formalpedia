-- Prove2me | solution 1 for Formalism.L2.Col.DOp_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:23:19.292413+00:00
-- url     : https://prove2.me/submissions/80e99808-0de2-435d-8702-e79da39cb137

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_9c.hex_ae.Thm_Formalism_L2_Col_GSD_nbr_ne_zero
import Theorems.hex_c0.hex_0f.Thm_Formalism_L2_Col_col_dnSet_class_inj
import Theorems.hex_5b.hex_e7.Thm_Formalism_L2_Col_CoefPk_V_nontrivial
import Theorems.hex_62.hex_bb.Thm_Formalism_L2_Col_DaG_apply
import Theorems.hex_89.hex_de.Thm_Formalism_L2_Col_DecoSet_dnSet_nonempty
import Theorems.hex_99.hex_8d.Thm_Formalism_L2_Col_T_unif
import Theorems.hex_b7.hex_a1.Thm_Formalism_L2_Col_moveHyp_of_ok
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word)
    (P : {P // P ∈ Pr.vT u}) : DOp W Ch u 0 P ≠ 0 := by
  have : NeZero (R.N 0) := ⟨(R.N_pos 0).ne'⟩
  have : Nontrivial (colGSD W Ch u 0).V := (colVal W u 0 (Pr.vT u) Pr.vGs).V_nontrivial
  let d : DecoSet X.E (R.N 0) (Pr.vT u) Pr.vGs := DecoSet.base X.E (R.N 0) (Pr.vT u) Pr.vGs
  obtain ⟨d0, hd0⟩ := d.dnSet_nonempty P (moveHyp_of_ok hPr u P) (T_unif hX hPr u P).1 (T_unif hX hPr u P).2
  refine (colGSD W Ch u 0).nbr_ne_zero (colOk W Ch hX u 0) (colFree W Ch hX hPr hbig u) (DOp W Ch u 0 P)
    (fun d => (DecoSet.dnSetA_finite d P (Pr.T u : 𝓞 X.E) 1).toFinset)
    (fun φ d => DaG_apply _ _ P _ 1 φ d) (d := d) (d0 := d0) ((Set.Finite.mem_toFinset _).2 hd0) ?_
  intro d' hd' hc
  exact col_dnSet_class_inj W Ch hX hPr hbig u P _ d d' d0 ((Set.Finite.mem_toFinset _).1 hd') hd0 hc
end Formalism.L2.Col
