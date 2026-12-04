-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.JLatOf.entry_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:28:28.779622+00:00
-- url     : https://prove2.me/submissions/11c0587d-a674-41d2-9f1f-31eabd207eaa

import Definitions.hex_34.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_LatticeHeightZeroEq
import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_9c.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_RedApplyCongr
import Theorems.hex_2e.hex_b5.Thm_Formalism_UG_P_tjcosets_mem_K_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Module
open Formalism.UG Formalism.UG.P
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JLatOf
open PositivityTheory.Rg.Rs
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {ϖ : w.adicCompletion E}
namespace PositivityTheory.Rg.Rs.JLatOf
theorem _root_.solution {N : ℕ} (κ : GLint (Fin N) (Ov E w)) (a b : Fin N) :
    ((κ : GL (Fin N) (w.adicCompletion E)) : Matrix (Fin N) (Fin N) (w.adicCompletion E)) a b ∈ Ov E w :=
  ((tjcosets_mem_K_iff (O := Ov E w) N (κ : GL (Fin N) (w.adicCompletion E))).1 κ.2).1 a b
end PositivityTheory.Rg.Rs.JLatOf
