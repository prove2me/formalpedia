-- Prove2me | solution 1 for Formalism.L2.Col.unipotentExtension_freeCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T00:01:33.68403+00:00
-- url     : https://prove2.me/submissions/72efe248-f962-48f0-93a7-2d01468c57d1

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Col
theorem _root_.solution {n' c' n c : ℕ} (xj : (Fin n' → E) →ₗ[E] (Fin n → E)) (t : Loc.FC n' c' n c → E) (f : Loc.FC n' c' n c) :
    Loc.xx1 xj t (Pi.single f.1.2 1) f.1.1 = t f := by
  unfold Loc.xx1
  rw [← LinearMap.toMatrix'_apply, LinearMap.toMatrix'_toLin', Matrix.of_apply, dif_pos f.2]
end Formalism.L2.Col
