-- Prove2me | Theorems.hex_23.hex_c5.Thm_Formalism_L2_Forms_rhoT_eq
-- name    : Formalism.L2.Forms.rhoT_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:57:31.366205+00:00
-- url     : https://prove2.me/theorems/23c5e5b7-718a-4091-b947-069e10711c16
-- title:
--   Forms: rho T eq
-- statement:
--   The Forms construction uses the rho T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FormsTied.lean#L134-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FormsTied.lean#L134-L141

import Definitions.hex_d1.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_LastCoordinateUniformizerVectorSpansOrthogonalLi
import Definitions.hex_f3.hex_ee.Def_Formalism_LocalToGlobal_HermitianForms_TransportT
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7}

theorem Formalism.L2.Forms.rhoT_eq {u : D.what₂.Word} {eV : (D.mem u).A.vT ≃ PlT D u} {K : ClsTied u 0 (Nat.zero_le _)}
    (W : ValTied u eV 0 (Nat.zero_le _) K) (v : (D.mem u).A.vT) (a : ((D.mem u).A.Fv v)ˣ) (k : ℤ)
    (hk : (k : (D.mem u).A.Fv v) = a) (δ : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (hδ : IsDia K.lev (eV v).1 (eV v).2 k δ) (g) (hg : g ∈ AdFun K.lev (embT D)) :
    (D.mem u).A.rhoT v a (fun c s => g (K.y c) (W.eY s)) = fun c s => g (K.y c * δ) (W.eY s) := by sorry
