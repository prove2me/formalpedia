-- Prove2me | solution 1 for Formalism.L2.Col.Deco.yOf_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T02:45:08.841046+00:00
-- url     : https://prove2.me/submissions/2d7f0e5a-c6b7-40c3-af54-d2e5ad8de260

import Definitions.hex_6c.hex_81.Def_Formalism_LocalToGlobal_Columns_RefXi1Above
import Definitions.hex_56.hex_43.Def_Formalism_LocalToGlobal_Columns_ExistsYOfOfMemYbSet
import Theorems.hex_30.hex_e8.Thm_Formalism_L2_Col_Deco_yOfAt_sub_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco
theorem _root_.solution {d : Deco E n ST SG} (hl : ∀ w, d.HasLift w) (hq2 : ∀ w : SG, ((qOf w.1 : ℕ) : 𝓞 E) ∉ w.1.asIdeal ^ 2)
    {v : ∀ w : SG, Fin n → 𝓞 E ⧸ w.1.asIdeal} {z : Sp E n} (hz : z ∈ d.yOf v) : d.yOf v = {z' | ∀ w : SG, z' - z ∈ d.at w.1} := by
  ext z'
  exact forall_congr' fun w => Deco.yOfAt_sub_iff (hl w) (hq2 w) (hz w)
end Deco
end Formalism.L2.Col
