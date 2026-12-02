-- Prove2me | Theorems.hex_17.hex_ce.Thm_Formalism_L2_Forms_DnTie_explicit
-- name    : Formalism.L2.Forms.DnTie.explicit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:35:28.72252+00:00
-- url     : https://prove2.me/theorems/17ce8005-86af-46b1-94c8-eaa440224b4d
-- title:
--   Dn Tie: explicit
-- statement:
--   The Dn Tie construction uses the explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TransportT.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TransportT.lean#L25-L34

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

theorem Formalism.L2.Forms.DnTie.explicit {P : LvTied u A i hi} {K : ClsTied u i hi} {W : ValTied u A.eV i hi K} (h : DnTie P K W)
    (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) (g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk i v c)) (hg0 : g ≠ 0) :
    ∃ (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi)) (κ : K.lev.U), ∀ f ∈ AdFun K.lev (embT D), ∀ s s',
      IsTr (atInf (embT D) γ.1.1) (W.eY s') (W.eY s) →
      (D.fm u).dnT i v c g (fun s => f (K.y ((D.fm u).dn i v c g)) (W.eY s)) s =
        (((K.lev.chi κ)⁻¹ : ℂˣ) : ℂ) * f (K.y ((D.fm u).dn i v c g)) (W.eY s') := by sorry
