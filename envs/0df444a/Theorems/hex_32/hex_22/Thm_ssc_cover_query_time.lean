-- Prove2me | Theorems.hex_32.hex_22.Thm_ssc_cover_query_time
-- name    : ssc_cover_query_time
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:42.706483+00:00
-- url     : https://prove2.me/theorems/3222dd08-e40e-58cf-8b35-ec4784a10961
-- title:
--   A single-tape inclusion–exclusion query
-- statement:
--   Decide whether exactly r of the allowed sets cover the queried window W in polynomial space and polynomial times two to the power of the cardinality of W transitions.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 4.1, Claim 4.4

import Definitions.hex_71.hex_e9.Def_SscCoverQuerySize
import Definitions.hex_3f.hex_08.Def_SscWordRequest
open Ssc Ssc.D1 Ssc.TapeTask Ssc.WordCode Ssc.WordCode.WordFunction Ssc.WordCode.WordRecords
open Ssc.CoverQueryTask Ssc.CoverCountTape

theorem ssc_cover_query_time :
    ∃q,∃M : Machine q,∃d,∀{n m : ℕ} (sets : Fin m→Finset (Fin n)) (W : Finset (Fin n))
      (J : Finset (Fin m)) (r : ℕ),
      let w := WordRequest.encode (context sets) (request W J r)
      let N := w.length+2
      ∃t≤N^d*2^W.card,HaltsUsing M w (fun b=>b=[decide (0<(solutions sets W J r).card)]) t (N^d) := by sorry
