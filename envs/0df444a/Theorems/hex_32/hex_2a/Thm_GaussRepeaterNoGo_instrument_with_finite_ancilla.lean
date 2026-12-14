-- Prove2me | Theorems.hex_32.hex_2a.Thm_GaussRepeaterNoGo_instrument_with_finite_ancilla
-- name    : GaussRepeaterNoGo.instrument_with_finite_ancilla
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:10:56.336668+00:00
-- url     : https://prove2.me/theorems/322a5e64-d5bc-5b41-ac01-301dbc3fbc09
-- title:
--   A continuous-record instrument extends to a finite ancillary system
-- statement:
--   Let $T$ be a completely positive normalized instrument with outcomes in a measure space $\Omega$. For a finite basis $A$, extending each outcome map by the identity on $\ell^2(A)$ gives a normalized instrument on the joint input. This includes outcome-by-outcome trace-class values and positivity for an additional finite ancillary system, as well as normalization of the total trace for arbitrary joint input states.
-- source:
--   https://arxiv.org/html/2606.05097v2, proof of Theorem 1, channel simulation and block coding with classical records

import Mathlib
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

namespace GaussRepeaterNoGo

theorem instrument_with_finite_ancilla {Ω I J A : Type} [MeasureSpace Ω] [Fintype A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T) :
    IsInstrument (fun x => tensorApply (T x) (A := A)) := by sorry

end GaussRepeaterNoGo
