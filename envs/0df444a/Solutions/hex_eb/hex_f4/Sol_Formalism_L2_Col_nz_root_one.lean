-- Prove2me | solution 1 for Formalism.L2.Col.nz_root_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:46:40.200032+00:00
-- url     : https://prove2.me/submissions/aeb11852-9b5f-4361-9012-1862beb03a05

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Theorems.hex_1b.hex_0f.Thm_Formalism_L2_Col_nz_one_of_congr
import Theorems.hex_6b.hex_91.Thm_Formalism_L2_Col_Fields_Ok_finrank_E


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
namespace Formalism.L2.Col
theorem _root_.solution {X : Fields} (hX : X.Ok) (w : HeightOneSpectrum (𝓞 X.E)) {g : ℕ} (hg : g.Prime)
    (hgw : (g : 𝓞 X.E) ∈ w.asIdeal) (hbig : 2 * X.f + 1 < g) {z : 𝓞 X.E}
    (hz : star ((z : 𝓞 X.E) : X.E) * ((z : 𝓞 X.E) : X.E) = 1) (h1 : z - 1 ∈ w.asIdeal) : z = 1 :=
  nz_one_of_congr hX.conjE w.isPrime.ne_top hg hgw (by rw [hX.finrank_E]; exact hbig) hz h1
end Formalism.L2.Col
