-- Prove2me | Theorems.hex_14.hex_76.Thm_PositivityTheory_Rg_Rs_JLatOf_mk_eq_iff
-- name    : PositivityTheory.Rg.Rs.JLatOf.mk_eq_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:41:41.920935+00:00
-- url     : https://prove2.me/theorems/1476276a-d1b6-55d6-ab31-a28918c54ede
-- title:
--   JLat Of: mk eq iff
-- statement:
--   The JLat Of construction uses the mk eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/LatticeReduction/RedApplyCongr.lean#L93-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/LatticeReduction/RedApplyCongr.lean#L93-L113

import Definitions.hex_34.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_LatticeHeightZeroEq
import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_9c.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_RedApplyCongr
import Theorems.hex_aa.hex_1a.Thm_GlobalTheory_InfAdeleCM_mk_eq_iff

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

theorem PositivityTheory.Rg.Rs.JLatOf.mk_eq_iff (hϖ : IsUnifV E w ϖ) {N : ℕ} (j : ℕ) (γ γ' : GLint (Fin N) (Ov E w)) :
    (QuotientGroup.mk ((γ : GL (Fin N) (w.adicCompletion E)) * dd hϖ N j) :
        GL (Fin N) (w.adicCompletion E) ⧸ GLint (Fin N) (Ov E w)) =
      QuotientGroup.mk ((γ' : GL (Fin N) (w.adicCompletion E)) * dd hϖ N j) ↔
    gmap (tjcosets_red (Ov E w) N γ) (Mj (Res E w) N j) = gmap (tjcosets_red (Ov E w) N γ') (Mj (Res E w) N j) := by sorry
