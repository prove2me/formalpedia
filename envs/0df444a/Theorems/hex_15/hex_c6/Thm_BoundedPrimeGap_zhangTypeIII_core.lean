-- Prove2me | Theorems.hex_15.hex_c6.Thm_BoundedPrimeGap_zhangTypeIII_core
-- name    : BoundedPrimeGap.zhangTypeIII_core
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T15:53:39.302029+00:00
-- url     : https://prove2.me/theorems/15c65705-3884-5a54-be44-2a23a93723c9
-- title:
--   Zhang §13–§14: Type III core estimate Delta(gamma;d,c)
-- statement:
--   Zhang (2014), §13 (13.1) and §14: for gamma of Type III,
--   (d,c)=1, x^{1/2-eps} < d < x^{1/2+2varpi}, d|P, (d,P0)<D1,
--   Delta(gamma;d,c) << x^{1-eps/2}/d.  Proof: smooth kappa_{N1} (Lemma 7), Weyl
--   shifts, factorise d1=rq, apply Lemma 12 to Z(k;m1,m2).  Lemma 12 is an
--   explicit parameter; the §13–§14 analytic algebra remains Open.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_db.hex_7b.Def_ZhangTheorem2Interface

import Definitions.hex_4e.hex_19.Def_ZhangTypeIIIInterface
open Filter
open Topology

namespace BoundedPrimeGap

theorem zhangTypeIII_core
    (ε : ℝ) (hε : 0 < ε) (h12 : TypeIII_Lemma12Bound ε) :
    TypeIII_CoreBound ε := by
  sorry

end BoundedPrimeGap
