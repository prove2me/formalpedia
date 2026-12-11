-- Prove2me | Theorems.hex_34.hex_73.Thm_ConantFreitagMubayiTerry2026_trace_algebraMap_of_odd
-- name    : ConantFreitagMubayiTerry2026.trace_algebraMap_of_odd
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:32:47.087708+00:00
-- url     : https://prove2.me/theorems/3473b62f-0935-5930-8c75-bffff8d2f637
-- title:
--   Fact 2.6: in odd degree and characteristic 2 the trace fixes the base field
-- statement:
--   If F is an extension of odd degree of a field K of characteristic 2, then Tr_{F/K}(a) = a for every a in K.
-- source:
--   G. Conant, J. Freitag, D. Mubayi and C. Terry, A solution to the Erdős-Evans-Welsh problem, arXiv:2612.09330v1 (2026), Section 2.3, Fact fact:trace

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem trace_algebraMap_of_odd {K F : Type} [Field K] [Field F] [Algebra K F] [CharP K 2]
    (hodd : Odd (Module.finrank K F)) (a : K) :
    Algebra.trace K F (algebraMap K F a) = a := by sorry

end ConantFreitagMubayiTerry2026
