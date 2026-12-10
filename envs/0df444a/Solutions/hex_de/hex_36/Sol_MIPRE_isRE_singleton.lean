-- Prove2me | solution 1 for MIPRE.isRE_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T14:53:33.640043+00:00
-- url     : https://prove2.me/submissions/3e14c86f-0c83-443f-aa06-5c1423687820

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost
theorem solution (s : BitStr) : IsRE ({s} : Set BitStr) := by
  unfold IsRE
  have h : PrimrecPred (fun a : BitStr => a = s) := Primrec.eq.comp Primrec.id (Primrec.const s)
  simpa using h.computablePred.to_re
