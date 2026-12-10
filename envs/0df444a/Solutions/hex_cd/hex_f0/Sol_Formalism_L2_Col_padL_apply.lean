-- Prove2me | solution 1 for Formalism.L2.Col.padL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:46:35.154883+00:00
-- url     : https://prove2.me/submissions/087054f5-38c8-4931-9276-cd450c94786e

import Definitions.hex_a4.hex_bd.Def_Formalism_LocalToGlobal_Columns_TiedXpV
import Definitions.hex_72.hex_53.Def_Formalism_LocalToGlobal_Columns_TiedAtT
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_8b.hex_3b.Def_Formalism_LocalToGlobal_Columns_TiedXpT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.Col
theorem _root_.solution (E : Type) [Field E] (n N : ℕ) (x : Fin n → E) (j : Fin N) :
    padL E n N x j = if h : (j : ℕ) < n then x ⟨j, h⟩ else 0 := rfl
end Formalism.L2.Col
