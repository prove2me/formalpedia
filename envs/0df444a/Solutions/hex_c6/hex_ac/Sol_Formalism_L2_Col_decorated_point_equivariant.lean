-- Prove2me | solution 1 for Formalism.L2.Col.decorated_point_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:00:13.024242+00:00
-- url     : https://prove2.me/submissions/30b780bb-1cd8-47bf-8dcf-621058695d1a

import Definitions.hex_f9.hex_1c.Def_Formalism_LocalToGlobal_Columns_Adelic
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution (H : Subgroup (GLG E n SG)) : DecoPtEqv hc n ST SG H := by
  exact decoPtEqv_of hc n ST SG H (decorated_lattice_exists hc n ST SG)
end Formalism.L2.Col
