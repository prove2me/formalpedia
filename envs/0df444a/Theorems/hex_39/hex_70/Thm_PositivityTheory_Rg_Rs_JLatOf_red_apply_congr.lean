-- Prove2me | Theorems.hex_39.hex_70.Thm_PositivityTheory_Rg_Rs_JLatOf_red_apply_congr
-- name    : PositivityTheory.Rg.Rs.JLatOf.red_apply_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:06.432802+00:00
-- url     : https://prove2.me/theorems/3970e4bb-3baf-5661-8e1a-ed989b5d0eb0
-- title:
--   JLat Of: red apply congr
-- statement:
--   The JLat Of construction uses the red apply congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/LatticeReduction/RedApplyCongr.lean#L81-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/LatticeReduction/RedApplyCongr.lean#L81-L91

import Definitions.hex_34.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_LatticeHeightZeroEq
import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_9c.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_RedApplyCongr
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

theorem PositivityTheory.Rg.Rs.JLatOf.red_apply_congr {N : ℕ} (κ κ' : GLint (Fin N) (Ov E w)) (a b : Fin N)
    (h : ((κ : GL (Fin N) (w.adicCompletion E)) : Matrix (Fin N) (Fin N) (w.adicCompletion E)) a b =
      ((κ' : GL (Fin N) (w.adicCompletion E)) : Matrix (Fin N) (Fin N) (w.adicCompletion E)) a b) :
    ((tjcosets_red (Ov E w) N κ : GL (Fin N) (Res E w)) : Matrix (Fin N) (Fin N) (Res E w)) a b =
      ((tjcosets_red (Ov E w) N κ' : GL (Fin N) (Res E w)) : Matrix (Fin N) (Fin N) (Res E w)) a b := by sorry
