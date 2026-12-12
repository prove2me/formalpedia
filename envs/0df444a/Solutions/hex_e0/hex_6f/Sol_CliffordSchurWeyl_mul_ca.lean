-- Prove2me | solution 1 for CliffordSchurWeyl.mul_ca
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:30:36.718908+00:00
-- url     : https://prove2.me/submissions/47646eda-9aa8-434d-9673-1a51de7abe43

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem solution (a b x : Int) : a * (b * x) = (a * b) * x := by ac_rfl
