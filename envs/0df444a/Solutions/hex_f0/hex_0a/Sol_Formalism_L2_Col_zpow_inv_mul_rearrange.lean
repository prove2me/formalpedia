-- Prove2me | solution 1 for Formalism.L2.Col.zpow_inv_mul_rearrange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:22:01.967328+00:00
-- url     : https://prove2.me/submissions/0fd691dd-3cb7-462b-9306-4253235c53c2

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (Z : E) (hq0 : Z ≠ 0) (a b d d' : ℤ) (K y : E) :
    (Z ^ (a + d))⁻¹ * (K * y) = (K * Z ^ (b - a)) * Z ^ (d' - d) * ((Z ^ (b + d'))⁻¹ * y) := by
  rw [zpow_sub₀ hq0, zpow_sub₀ hq0, zpow_add₀ hq0, zpow_add₀ hq0]
  field_simp
end Formalism.L2.Col
