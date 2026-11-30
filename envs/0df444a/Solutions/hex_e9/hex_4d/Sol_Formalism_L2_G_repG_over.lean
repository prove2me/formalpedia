-- Prove2me | solution 1 for Formalism.L2.G.repG_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:55:55.247048+00:00
-- url     : https://prove2.me/submissions/4ee675bd-043d-4520-b06e-80632b676bad

import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
import Definitions.hex_83.hex_ad.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_FiniteClassSetOfLe
import Definitions.hex_80.hex_f9.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteCompG
import Theorems.hex_e4.hex_a5.Thm_Formalism_L2_G_trivG_over

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
  (σE : E →ₐ[F] E) (J : Matrix (Fin N) (Fin N) E)
  (Uloc : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL (Fin N) (E ⊗[F] v.adicCompletion F)))
namespace Formalism.L2.G
theorem _root_.solution (p : ℕ) (i : compG σE J Uloc p) (v : HeightOneSpectrum (𝓞 F)) (h : ((p : ℕ) : 𝓞 F) ∈ v.asIdeal) :
    bc (prV (E := E) v) (repG σE J Uloc p i : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) = 1 :=
  trivG_over σE J p _ v h
end Formalism.L2.G
