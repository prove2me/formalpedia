-- Prove2me | Theorems.hex_2a.hex_42.Thm_Formalism_L2_Forms_UpTie_explicit
-- name    : Formalism.L2.Forms.UpTie.explicit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:39:35.408539+00:00
-- url     : https://prove2.me/theorems/2a422745-43a3-5954-bcf0-3e4a10eb356f
-- title:
--   Up Tie: explicit
-- statement:
--   The Up Tie construction uses the explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TransportT.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TransportT.lean#L13-L22

import Definitions.hex_9b.hex_10.Def_Formalism_LocalToGlobal_HermitianForms_PrkSmul
import Definitions.hex_f2.hex_b9.Def_Formalism_LocalToGlobal_HermitianForms_Transport
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_f3.hex_ee.Def_Formalism_LocalToGlobal_HermitianForms_TransportT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word} {A : AtTTied u} {i : ℕ} {hi : i ≤ D.R.m}
set_option maxHeartbeats 4000000

theorem Formalism.L2.Forms.UpTie.explicit {P : LvTied u A i hi} {K : ClsTied u i hi} {W : ValTied u A.eV i hi K} (h : UpTie P K W)
    (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) (z : ↥(Ld D u i hi c)) (hz : (D.fm u).fv i v c (P.pr v c z) = 1) :
    ∃ (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi)) (κ : K.lev.U), ∀ g ∈ AdFun K.lev (embT D), ∀ s s',
      IsTr (atInf (embT D) γ.1.1) (W.eY s') (W.eY s) →
      (D.fm u).upT i v c (P.pr v c z) (fun s => g (K.y ((D.fm u).up i v c (P.pr v c z))) (W.eY s)) s =
        (((K.lev.chi κ)⁻¹ : ℂˣ) : ℂ) * g (K.y ((D.fm u).up i v c (P.pr v c z))) (W.eY s') := by sorry
