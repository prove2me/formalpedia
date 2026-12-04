-- Prove2me | solution 1 for Formalism.IndefR.Fock.KV.sig_Wc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:43:42.195799+00:00
-- url     : https://prove2.me/submissions/6c36ece2-321f-4a7e-9781-c724389628e9

import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
import Definitions.hex_ed.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjLemmas
import Definitions.hex_98.hex_63.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ParabolicAtStandardWeylElement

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
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace Formalism.IndefR.Fock.KV
theorem _root_.solution (i : Fin D.R.m) (τ : D.what₂.Tau) : (Wc D i).sig (tauE D τ) = D.R.sigW ((i : ℕ) + 1) :=
  D.sp.W_sigval _ (Nat.le_add_left _ _) i.2 _
end Formalism.IndefR.Fock.KV
