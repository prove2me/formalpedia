-- Prove2me | solution 1 for Formalism.IndefR.Fock.KV.tauE_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:06:07.057591+00:00
-- url     : https://prove2.me/submissions/1f4d0387-6b04-49b2-bf88-89084af8cc12

import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
import Definitions.hex_ed.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjLemmas
import Definitions.hex_98.hex_63.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ParabolicAtStandardWeylElement
import Theorems.hex_a8.hex_93.Thm_Formalism_FrobeniusOrbits_OrbitSg_emb_injective
import Theorems.hex_49.hex_52.Thm_Formalism_IndefR_Conj_emb_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.FrobeniusOrbits Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Links Formalism.IndefR.Mult Finset
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.KV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fock.KV
theorem _root_.solution {τ ρ : D.what₂.Tau} (h : tauE D τ = tauE D ρ) : τ = ρ :=
  D.eTau.injective (Subtype.ext (Formalism.IndefR.Conj.emb_injective h))
end Formalism.IndefR.Fock.KV
