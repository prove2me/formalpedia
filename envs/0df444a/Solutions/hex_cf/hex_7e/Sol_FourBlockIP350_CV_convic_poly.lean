-- Prove2me | solution 1 for FourBlockIP350.CV.convic_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:25.665802+00:00
-- url     : https://prove2.me/submissions/b7acf935-4a5a-4c1b-b118-dbdf979efe9c

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_4e.hex_0c.Def_FourBlockIP350_CV_Spec
import Definitions.hex_76.hex_38.Def_FourBlockIP350_CV_C
open FourBlockIP350.CV FourBlockIP350.Main OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem solution {β : Type} [Coding β] (d ρ : β → ℕ) (hd : Poly d) (hρ : Poly ρ)
    (J : β × List ℤ → ℤ) (hJ : Poly J) :
    ∃ m : β × List Unit → List ℤ, Poly m ∧ CMSpec d ρ J m :=
  FourBlockIP350.CV.P.convic_poly' d ρ hd hρ J hJ
