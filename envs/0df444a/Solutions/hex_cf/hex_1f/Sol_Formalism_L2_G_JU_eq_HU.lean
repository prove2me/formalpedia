-- Prove2me | solution 1 for Formalism.L2.G.JU_eq_HU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:25:41.191368+00:00
-- url     : https://prove2.me/submissions/9e035745-c357-43ea-96aa-5ff8ee15d00d

import Definitions.hex_24.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_PsiZeroNontrivialCharacter
import Definitions.hex_1c.hex_67.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LamHLocPrinc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
  (σE : E →ₐ[F] E) (J : Matrix (Fin N) (Fin N) E) (v : HeightOneSpectrum (𝓞 F))
  (spl : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F) (fr : GL (Fin N) (v.adicCompletion F))
namespace Formalism.L2.G
theorem _root_.solution (a t : ℕ) (fixLast : Bool) (fc : ℕ) :
    JU σE J v spl fr a t fixLast fc = HU σE J v spl fr (JBar (resV F v) N a t fixLast fc) := rfl
end Formalism.L2.G
