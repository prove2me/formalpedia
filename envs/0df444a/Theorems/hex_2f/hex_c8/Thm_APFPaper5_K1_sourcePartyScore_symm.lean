-- Prove2me | Theorems.hex_2f.hex_c8.Thm_APFPaper5_K1_sourcePartyScore_symm
-- name    : APFPaper5.K1.sourcePartyScore_symm
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T17:42:10.000249+00:00
-- url     : https://prove2.me/theorems/2fc8d1c2-9b58-426e-89c8-096f5be184f5
-- title:
--   sourcePartyScore symm
-- statement:
--   Result: sourcePartyScore symm. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem sourcePartyScore_symm (w : Record → ℝ) (maintained : P → Set Record)
--       (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
--       (dist : ι → D) (i j : ι) :
--       sourcePartyScore w maintained sufficient usesToRealize dist i j =
--         sourcePartyScore w maintained sufficient usesToRealize dist j i
--   ```
--
--   Module context and limits: Given finite source data, nonnegative weights and SourceCounted, the party table has the displayed algebraic properties under identity role exchange. Mark classes and the exchange are supplied constructions; original physical readouts and full Paper 5 K1 coverage are not established.
--
--   Source scope parameters:
--
--   ```lean
--   variable {ι : Type*} [Fintype ι] [DecidableEq ι]
--   variable {D P R Record : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq D]
--     [Fintype Record]
--   ```
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K1_identity_exchange:119; pullbacks v39; source SHA-256 5c26600eda7b721f5defddee45946b97673ab369046eb093a904b83070e50125']

import Definitions.hex_b4.hex_01.Def_APFPaper5_K1_identity_exchange_Vocabulary
import Theorems.hex_44.hex_27.Thm_APFPaper5_K1_sourceNeeds_mono
import Theorems.hex_13.hex_64.Thm_APFPaper5_K1_source_own_record_of_alone_not_rest
import Theorems.hex_01.hex_f3.Thm_APFPaper5_K1_source_party_score_meets_K1
import Theorems.hex_ea.hex_eb.Thm_APFPaper5_K1_source_counted_family_meets_K1
import Theorems.hex_e4.hex_18.Thm_APFPaper5_K1_leastBill_nonneg
import Theorems.hex_73.hex_01.Thm_APFPaper5_K1_leastBill_le_bill
import Theorems.hex_35.hex_3b.Thm_APFPaper5_K1_le_leastBill
import Theorems.hex_b9.hex_dd.Thm_APFPaper5_K1_leastBill_pos_iff
import Theorems.hex_18.hex_8b.Thm_APFPaper5_K1_source_counted_family_meets_K1_leastBill
import Theorems.hex_51.hex_a2.Thm_APFPaper5_K1_familyNeeds_eq_sourceNeeds
import Theorems.hex_1b.hex_54.Thm_APFPaper5_K1_cost_le_leastBill
import Theorems.hex_c4.hex_5d.Thm_APFPaper5_K1_leastBill_eq_cost_of_kept_alone
import Theorems.hex_63.hex_2e.Thm_APFPaper5_K1_ledgerPartyScore_eq_source
import Theorems.hex_45.hex_6d.Thm_APFPaper5_K1_counted_iff_sourceCounted
import Theorems.hex_9a.hex_a1.Thm_APFPaper5_K1_sourceCounted_leastBill_of_counted
import Theorems.hex_6e.hex_5e.Thm_APFPaper5_K1_PaidPair_source_counted_pair_meets_K1
import Theorems.hex_1f.hex_d0.Thm_APFPaper5_K1_exchanged_eq_ledger_add_orientation
import Theorems.hex_9c.hex_79.Thm_APFPaper5_K1_ledgerForm_posDef
import Theorems.hex_ab.hex_28.Thm_APFPaper5_K1_diagonal_parallelogram
import Theorems.hex_13.hex_ae.Thm_APFPaper5_K1_atomTable_symm
import Theorems.hex_c9.hex_e2.Thm_APFPaper5_K1_atomTable_form
import Theorems.hex_1c.hex_90.Thm_APFPaper5_K1_atomTable_nonneg
import Theorems.hex_f5.hex_af.Thm_APFPaper5_K1_record_book_table_satisfies_K1
set_option autoImplicit false
universe apfNative_u_1 apfNative_u_2 apfNative_u_4 apfNative_u_5

theorem APFPaper5.K1.sourcePartyScore_symm :
∀ {D : Type apfNative_u_1} {P : Type apfNative_u_2} {Record : Type apfNative_u_4} {ι : Type apfNative_u_5}
  [inst : Fintype.{apfNative_u_5} ι] [inst_1 : DecidableEq.{apfNative_u_5 + 1} ι]
  [inst_2 : DecidableEq.{apfNative_u_1 + 1} D] [inst_3 : Fintype.{apfNative_u_4} Record] (w : Record → Real)
  (maintained : P → Set.{apfNative_u_4} Record) (sufficient : P → Set.{apfNative_u_4} Record → D → Prop)
  (usesToRealize : P → D → Set.{apfNative_u_4} Record → Prop) (dist : ι → D) (i j : ι),
  @Eq.{1} Real
    (@APFPaper5.K1.sourcePartyScore.{apfNative_u_1, apfNative_u_2, apfNative_u_4, apfNative_u_5} D P Record ι inst
      inst_1 inst_2 inst_3 w maintained sufficient usesToRealize dist i j)
    (@APFPaper5.K1.sourcePartyScore.{apfNative_u_1, apfNative_u_2, apfNative_u_4, apfNative_u_5} D P Record ι inst
      inst_1 inst_2 inst_3 w maintained sufficient usesToRealize dist j i) := by sorry
