-- Prove2me | solution 1 for PositivityTheory.RgGu.NR.Compl.irr_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:05:28.944874+00:00
-- url     : https://prove2.me/submissions/ff19fa4e-adc4-407b-aa02-ea1d4b1e132e

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_e2.hex_c2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SesquilinearFlipConj
import Definitions.hex_7c.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ComplementaryOf
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open PositivityTheory.RgGu.NR.Compl
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace PositivityTheory.RgGu.NR.Compl
theorem _root_.solution {ρ : Representation ℂ G V} (h : ρ.IsIrreducible) (W : Submodule ℂ V)
    (hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  (eq_bot_or_eq_top (⟨W, hW⟩ : Subrepresentation ρ)).imp (congrArg Subrepresentation.toSubmodule)
    (congrArg Subrepresentation.toSubmodule)
end PositivityTheory.RgGu.NR.Compl
